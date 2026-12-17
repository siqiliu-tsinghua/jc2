"""Transient user service for lean_memory.py, following Serval's isolated checks."""

import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent.parent
TASKS = 512
JOB_DIR = "J2_LEAN_JOB_DIR"


def group_path():
    unit = Path(os.environ[JOB_DIR]).name + ".service"
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if line.startswith("0::/"):
            path = Path("/sys/fs/cgroup") / line[4:]
            for group in (path, *path.parents):
                if group.name == unit:
                    return group
    raise ValueError(f"expected a cgroup v2 for {unit}")


def counters(group):
    events = dict(line.split() for line in (group / "memory.events").read_text().splitlines())
    data = {
        "peak": int((group / "memory.peak").read_text()),
        "oom_kill": int(events["oom_kill"]),
    }
    if "oom_group_kill" in events:
        data["oom_group_kill"] = int(events["oom_group_kill"])
    swap_peak = group / "memory.swap.peak"
    if swap_peak.is_file():
        data["swap_peak"] = int(swap_peak.read_text())
    return data


def check_controls(group, limit_mib, threads):
    expected = {"memory.max": limit_mib << 20, "memory.swap.max": 0,
                "memory.oom.group": 1, "pids.max": TASKS}
    for key, value in expected.items():
        actual = (group / key).read_text().strip()
        if actual != str(value):
            raise ValueError(f"{key} is {actual}, expected {value}")
    quota, period = (group / "cpu.max").read_text().split()
    if quota == "max" or int(quota) != threads * int(period):
        raise ValueError(f"unexpected cpu.max: {quota} {period}")
    counters(group)  # Both counters must be available before starting Lean.


def report():
    # ExecStopPost runs even when the entire build was killed by the kernel.
    data = counters(group_path())
    data.update(result=os.environ["SERVICE_RESULT"], kind=os.getenv("EXIT_CODE"),
                status=os.getenv("EXIT_STATUS"))
    (Path(os.environ[JOB_DIR]) / "result.json").write_text(json.dumps(data))


def outcome(data, runner_code):
    if data["oom_kill"] or data.get("oom_group_kill") or data["result"] == "oom-kill":
        return 137
    if data["result"] == "timeout":
        return 124
    if data["kind"] in ("killed", "dumped"):
        sig = signal.Signals.__members__.get("SIG" + str(data["status"]))
        if sig is not None:
            return 128 + sig
    if data["kind"] == "exited" and data["result"] in ("success", "exit-code"):
        code = int(data["status"])
        if code or not runner_code:
            return code
    return 125


def launch(limit_mib, threads, args):
    parent = ROOT / ".lake" / "tmp"
    parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="j2-lean-", dir=parent) as tmp:
        unit = Path(tmp).name + ".service"
        command = [
            "systemd-run", "--user", "--wait", "--pipe", "--collect", "--quiet",
            "--service-type=exec", "--expand-environment=no", f"--unit={unit}",
            f"--working-directory={ROOT}", f"--setenv={JOB_DIR}={tmp}",
            f"--property=MemoryMax={limit_mib << 20}", "--property=MemorySwapMax=0",
            "--property=OOMPolicy=kill", "--property=KillMode=control-group",
            "--property=TimeoutStopSec=5s", "--property=LimitCORE=0",
            f"--property=TasksMax={TASKS}",
            f"--property=CPUQuota={threads * 100}%",
            "--property=ExecStopPost=/usr/bin/env python3 tools/lean_cgroup.py",
        ]
        for key in ("PATH", "ELAN_HOME", "ELAN_TOOLCHAIN", "LAKE_HOME", "LEAN_PATH",
                    "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_CC"):
            if key in os.environ:
                command.append(f"--setenv={key}")
        command += ["--", sys.executable, "-u", "tools/lean_memory.py", "--worker", *args]
        client = subprocess.Popen(command, start_new_session=True)
        try:
            code = client.wait()
        except BaseException:
            # Stopping the local systemd-run client alone would leave Lake running.
            client.terminate()
            client.wait()
            stopped = subprocess.run(["systemctl", "--user", "stop", unit], timeout=30)
            if stopped.returncode not in (0, 5):  # 5 means the unit is already gone.
                stopped.check_returncode()
            raise
        path = Path(tmp) / "result.json"
        if not path.exists():
            raise ValueError("no cgroup report received, check the user systemd service")
        data = json.loads(path.read_text())
        swap = f"memory.swap.peak={data['swap_peak']} B, " if "swap_peak" in data else ""
        groups = f"oom_group_kill={data['oom_group_kill']}, " if "oom_group_kill" in data else ""
        print(f"Cgroup memory.peak={data['peak'] / 2**20:.1f} MiB, {swap}"
              f"oom_kill={data['oom_kill']}, {groups}result={data['result']}", file=sys.stderr)
        return outcome(data, code)


if __name__ == "__main__":
    report()
