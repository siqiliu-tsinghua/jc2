"""Run with python3 -m unittest discover -s tools. No live service is needed."""

from contextlib import redirect_stderr
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import lean_cgroup as cg
import lean_memory


class IsolationTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        for name, value in {
            "memory.max": 4096 << 20, "memory.swap.max": 0, "memory.oom.group": 1,
            "pids.max": cg.TASKS, "cpu.max": "200000 100000",
            "memory.events": "oom 1\noom_kill 0\n", "memory.peak": 4096,
        }.items():
            (self.root / name).write_text(str(value))

    def test_controls_are_verified_before_launch(self):
        cg.check_controls(self.root, 4096, 2)
        for key, bad in {
            "memory.max": "max", "memory.swap.max": "1", "memory.oom.group": "0",
            "cpu.max": "max 100000", "pids.max": "max", "memory.events": "oom 1",
        }.items():
            with self.subTest(key=key):
                path = self.root / key
                original = path.read_text()
                path.write_text(bad)
                with self.assertRaises((ValueError, KeyError)):
                    cg.check_controls(self.root, 4096, 2)
                path.write_text(original)
        (self.root / "memory.peak").unlink()
        with self.assertRaises(FileNotFoundError):
            cg.check_controls(self.root, 4096, 2)

    def test_report_after_group_kill(self):
        (self.root / "memory.events").write_text("oom 1\noom_kill 3\n")
        (self.root / "memory.swap.peak").write_text("0")
        env = {cg.JOB_DIR: str(self.root), "SERVICE_RESULT": "oom-kill"}
        with patch.dict(os.environ, env), patch.object(cg, "group_path", return_value=self.root):
            cg.report()
        result = json.loads((self.root / "result.json").read_text())
        self.assertEqual((result["oom_kill"], result["peak"], result["swap_peak"]), (3, 4096, 0))
        self.assertEqual(cg.outcome(result, 1), 137)

    def test_outcomes(self):
        for result, kind, status, runner, expected in [
            ("success", "exited", "0", 0, 0), ("success", "exited", "0", 1, 125),
            ("exit-code", "exited", "3", 1, 3), ("timeout", "killed", "TERM", 1, 124),
            ("signal", "killed", "TERM", 1, 143), ("oom-kill", "killed", "KILL", 1, 137),
        ]:
            data = dict(result=result, kind=kind, status=status, oom_kill=0)
            self.assertEqual(cg.outcome(data, runner), expected)

    def test_no_report_is_a_failure(self):
        with patch.object(cg, "ROOT", self.root), patch.object(cg.subprocess, "Popen") as client:
            client.return_value.wait.return_value = 0
            with self.assertRaisesRegex(ValueError, "no cgroup report"):
                cg.launch(4096, 2, ["lake", "build"])
            command = client.call_args.args[0]
            for control in ["MemoryMax=4294967296", "MemorySwapMax=0", "OOMPolicy=kill",
                            "KillMode=control-group", "CPUQuota=200%"]:
                self.assertIn("--property=" + control, command)

    @patch("signal.signal")
    def test_no_silent_fallback_to_sampling(self, _signal):
        with (patch.object(cg, "launch", side_effect=OSError("no bus")),
              patch.object(lean_memory, "run") as run,
              patch.object(sys, "argv", ["lean_memory.py", "lake", "build"]),
              redirect_stderr(io.StringIO())):
            self.assertEqual(lean_memory.main(), 125)
            run.assert_not_called()

    @patch("signal.signal")
    def test_direct_check_uses_single_thread(self, _signal):
        argv = ["lean_memory.py", "--sample-only", "lean", "Checks/Degree344.lean"]
        with patch.object(sys, "argv", argv), patch.object(lean_memory, "run") as run:
            lean_memory.main()
            run.assert_called_once_with(
                ["lake", "env", "lean", "-j1", "Checks/Degree344.lean"], 6144, 6144, 1)

    def test_interrupt_stops_this_unit(self):
        with (patch.object(cg, "ROOT", self.root), patch.object(cg.subprocess, "Popen") as client,
              patch.object(cg.subprocess, "run") as stop):
            client.return_value.wait.side_effect = [KeyboardInterrupt, 0]
            stop.return_value.returncode = 0
            with self.assertRaises(KeyboardInterrupt):
                cg.launch(4096, 2, ["lake", "build"])
            unit = next(arg[7:] for arg in client.call_args.args[0] if arg.startswith("--unit="))
            stop.assert_called_once_with(["systemctl", "--user", "stop", unit], timeout=30)


if __name__ == "__main__":
    unittest.main()
