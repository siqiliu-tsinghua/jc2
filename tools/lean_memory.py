"""Run Lean or Lake in a systemd user service with a hard memory limit and no swap.

Run from the project root. Examples:
    python3 tools/lean_memory.py lake build J2.ThreeSeventyNine.Table
    python3 tools/lean_memory.py --top 10 lake build
    python3 tools/lean_memory.py --limit-mib 4096 lean Checks/Degree344.lean

The cgroup covers the entire build, including charged file pages. A separate
watchdog stops at a lower anonymous + swap threshold to leave headroom for
other charges and sampling delay. Use --sample-only explicitly on systems
without the required cgroup v2 controllers or user bus.
"""

import argparse
from contextlib import suppress
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


def read_kib(path, fields):
    with path.open() as source:
        return sum(int(line.split()[1]) for line in source if line.startswith(fields))


def available_kib():
    return read_kib(Path("/proc/meminfo"), ("MemAvailable:",))


def memory_kib(pid):
    """Return total, largest usage and its PID, including Lake worker children."""
    todo = [pid]
    seen = set()
    total = 0
    largest, owner = 0, pid
    while todo:
        current = todo.pop()
        if current in seen:
            continue
        seen.add(current)
        root = Path("/proc") / str(current)
        try:
            used = read_kib(root / "status", ("RssAnon:", "VmSwap:"))
            total += used
            if used > largest:
                largest, owner = used, current
            for path in (root / "task").glob("*/children"):
                try:
                    todo.extend(map(int, path.read_text().split()))
                except (FileNotFoundError, ProcessLookupError):
                    pass  # worker finished during sampling
        except (FileNotFoundError, ProcessLookupError):
            pass
    return total, largest, owner


def process_label(pid):
    """Keep the source name for diagnostics even if the compiler later exits."""
    root = Path("/proc") / str(pid)
    with suppress(OSError):
        name = (root / "comm").read_text().strip()
        if name == "lean":
            for arg in (root / "cmdline").read_bytes().split(b"\0"):
                if arg.endswith(b".lean"):
                    return os.fsdecode(arg)
        return name
    return f"PID {pid}"


def stop_group(proc):
    """Stop only the new session created for this build."""
    # Keep the session leader unreaped until the last signal. A Lake parent
    # may exit promptly on SIGTERM while a compiler is still alive.
    with suppress(ProcessLookupError):
        os.killpg(proc.pid, signal.SIGTERM)
        time.sleep(0.5)
        os.killpg(proc.pid, signal.SIGKILL)
    proc.wait()


def run(command, stop_mib, reserve_mib, threads, top=0, *, wait=False):
    import fcntl

    # Lock the project directory, without leaving a lock file after an OOM.
    fd = os.open(".", os.O_RDONLY | os.O_DIRECTORY)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX if wait else fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("Another guarded build is running in this directory.", file=sys.stderr)
            return 1
        if available_kib() < reserve_mib * 1024:
            print(f"Less than {reserve_mib} MiB available, build skipped.", file=sys.stderr)
            return 1
        start = time.monotonic()
        peak = 0
        detail = ""
        warned_pid = None
        files = {}
        last_owner = None
        label = ""
        proc = subprocess.Popen(
            command, start_new_session=True, env=dict(os.environ, LEAN_NUM_THREADS=str(threads))
        )
        try:
            while proc.poll() is None:
                used, largest, owner = memory_kib(proc.pid)
                if owner != last_owner or not label.endswith(".lean"):
                    label = process_label(owner)
                    last_owner = owner
                if top and label.endswith(".lean"):
                    files[label] = max(files.get(label, 0), largest)
                if used > peak:
                    peak = used
                    detail = f", largest process {label} ({largest / 1024:.1f} MiB)"
                if owner != warned_pid and used >= stop_mib * 1024 * 0.9:
                    # The cgroup may be killed before the final sample is printed.
                    print(f"High memory usage: {used / 1024:.1f} MiB near {label}",
                          file=sys.stderr, flush=True)
                    warned_pid = owner
                if used >= stop_mib * 1024:
                    print(f"Stopping build at {used / 1024:.1f} MiB anonymous + swap "
                          f"(watchdog threshold {stop_mib} MiB) near {label}.",
                          file=sys.stderr, flush=True)
                    return 1
                if available_kib() < reserve_mib * 1024:
                    print(f"Less than {reserve_mib} MiB available, stopping build.", file=sys.stderr)
                    return 1
                time.sleep(0.1)
            return proc.returncode if proc.returncode >= 0 else 128 - proc.returncode
        finally:
            if proc.poll() is None:
                stop_group(proc)
            elapsed = time.monotonic() - start
            for name in sorted(files, key=files.get, reverse=True)[:top]:
                print(f"Sampled Lean process {files[name] / 1024:.1f} MiB {name}", file=sys.stderr)
            print(f"Sampled peak (anonymous + swap) {peak / 1024:.1f} MiB "
                  f"in {elapsed:.1f}s{detail}", file=sys.stderr)
    finally:
        os.close(fd)


def stop_requested(signum, _frame):
    # Exit through the same cleanup as Ctrl-C, including the detached build.
    raise SystemExit(128 + signum)


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
        allow_abbrev=False,
    )
    parser.add_argument("--limit-mib", type=int, default=6144,
                        help="hard cgroup memory budget in MiB (default 6144)")
    parser.add_argument("--stop-mib", type=int,
                        help="stop at this much anonymous + swap in MiB "
                             "(default 5/6 of --limit-mib, or all of it with --sample-only)")
    parser.add_argument("--reserve-mib", type=int, default=6144,
                        help="stop below this system MemAvailable (default 6144)")
    parser.add_argument("--threads", type=int, default=1,
                        help="set LEAN_NUM_THREADS and the service CPU quota (default 1)")
    parser.add_argument("--top", type=int, default=0, metavar="N",
                        help="list N files with the largest sampled Lean processes")
    parser.add_argument("--wait", action="store_true",
                        help="wait for another guarded build in this project to finish")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sample-only", action="store_true",
                      help="only sample /proc, without cgroup isolation or swap control")
    mode.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("program", choices=("lake", "lean"))
    parser.add_argument("args", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if min(args.threads, args.limit_mib, args.reserve_mib) <= 0:
        parser.error("threads and memory budgets must be positive")
    if args.stop_mib is None:
        # At the hard limit even a single Lean process can still have less
        # anonymous RSS than the budget. Page tables and file pages count too.
        args.stop_mib = args.limit_mib if args.sample_only else max(1, args.limit_mib * 5 // 6)
    if not 0 < args.stop_mib <= args.limit_mib:
        parser.error("--stop-mib must be positive and at most --limit-mib")
    if args.top < 0:
        parser.error("--top must be nonnegative")
    if not Path("/proc/thread-self/children").exists() or not available_kib():
        parser.error("requires Linux /proc with thread children and MemAvailable")
    signal.signal(signal.SIGTERM, stop_requested)
    signal.signal(signal.SIGHUP, stop_requested)
    if not args.sample_only:
        import lean_cgroup
        try:
            if not args.worker:
                return lean_cgroup.launch(args.limit_mib, args.threads, sys.argv[1:])
            group = lean_cgroup.group_path()
            lean_cgroup.check_controls(group, args.limit_mib, args.threads)
            print(f"Verified {group.name}: {args.limit_mib} MiB, swap=0, "
                  f"CPU={args.threads * 100}%, tasks={lean_cgroup.TASKS}, "
                  f"watchdog={args.stop_mib} MiB", file=sys.stderr)
        except (KeyError, OSError, ValueError, subprocess.SubprocessError) as exc:
            print(f"Build isolation failed: {exc}", file=sys.stderr)
            return 125
    command = ["lake"] if args.program == "lake" else ["lake", "env", "lean", f"-j{args.threads}"]
    result = run(command + args.args, args.stop_mib, args.reserve_mib, args.threads, args.top,
                 wait=args.wait)
    if args.program == "lean" and result == 0:
        # Linux reports KiB for reaped children, including file-backed pages.
        # If Lake was stopped before reaping Lean this could be Lake's RSS alone.
        import resource
        rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        if rss:
            print(f"Peak RSS of largest child {rss / 1024:.1f} MiB", file=sys.stderr)
    return result


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(130)
