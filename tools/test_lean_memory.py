"""Run with python3 -m unittest discover -s tools. No live service is needed."""

from contextlib import redirect_stderr
import io
import json
import os
from pathlib import Path
import signal
import sys
import tempfile
import unittest
from unittest.mock import Mock, call, patch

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
        (self.root / "memory.events").write_text("oom 1\noom_kill 3\noom_group_kill 1\n")
        (self.root / "memory.swap.peak").write_text("0")
        env = {cg.JOB_DIR: str(self.root), "SERVICE_RESULT": "oom-kill"}
        with patch.dict(os.environ, env), patch.object(cg, "group_path", return_value=self.root):
            cg.report()
        result = json.loads((self.root / "result.json").read_text())
        self.assertEqual((result["oom_kill"], result["peak"], result["swap_peak"]), (3, 4096, 0))
        self.assertEqual(result["oom_group_kill"], 1)
        self.assertEqual(cg.outcome(result, 1), 137)
        self.assertEqual(cg.outcome(dict(result, oom_kill=0, result="signal"), 1), 137)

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
    def test_watchdog_leaves_room_for_other_cgroup_charges(self, _signal):
        for flags, limit, stop in [
            ([], 6144, 5120),
            (["--limit-mib", "4096"], 4096, 3413),
            (["--limit-mib", "4096", "--stop-mib", "3072"], 4096, 3072),
        ]:
            argv = ["lean_memory.py", "--worker", *flags, "lake", "build"]
            with (self.subTest(flags=flags), patch.object(sys, "argv", argv),
                  patch.object(cg, "group_path", return_value=self.root),
                  patch.object(cg, "check_controls") as check,
                  patch.object(lean_memory, "run", return_value=0) as run,
                  redirect_stderr(io.StringIO()) as log):
                self.assertEqual(lean_memory.main(), 0)
                check.assert_called_once_with(self.root, limit, 1)
                run.assert_called_once_with(["lake", "build"], stop, 6144, 1, 0, wait=False)
                self.assertIn(f"watchdog={stop} MiB", log.getvalue())

    def test_invalid_watchdog_threshold_rejected_before_service(self):
        for threshold in ("0", "-1", "4097"):
            argv = ["lean_memory.py", "--limit-mib", "4096", "--stop-mib", threshold, "lake"]
            with (self.subTest(threshold=threshold), patch.object(sys, "argv", argv),
                  patch.object(cg, "launch") as launch, redirect_stderr(io.StringIO()) as log,
                  self.assertRaises(SystemExit) as error):
                lean_memory.main()
            self.assertEqual(error.exception.code, 2)
            self.assertIn("--stop-mib must be positive", log.getvalue())
            launch.assert_not_called()

    @patch("signal.signal")
    def test_direct_check_uses_single_thread(self, _signal):
        argv = ["lean_memory.py", "--sample-only", "--wait", "lean", "Checks/Degree344.lean"]
        with (patch.object(sys, "argv", argv), patch.object(lean_memory, "run", return_value=0) as run,
              patch("resource.getrusage") as usage, redirect_stderr(io.StringIO()) as log):
            usage.return_value.ru_maxrss = 800 * 1024
            self.assertEqual(lean_memory.main(), 0)
            run.assert_called_once_with(
                ["lake", "env", "lean", "-j1", "Checks/Degree344.lean"], 6144, 6144, 1, 0, wait=True)
            self.assertIn("Peak RSS of largest child 800.0 MiB", log.getvalue())

    @patch("signal.signal")
    def test_failed_check_does_not_report_incomplete_child_rss(self, _signal):
        argv = ["lean_memory.py", "--sample-only", "lean", "Checks/Degree344.lean"]
        with (patch.object(sys, "argv", argv), patch.object(lean_memory, "run", return_value=1),
              patch("resource.getrusage") as usage, redirect_stderr(io.StringIO()) as log):
            self.assertEqual(lean_memory.main(), 1)
            usage.assert_not_called()
            self.assertNotIn("Peak RSS", log.getvalue())

    def test_top_reports_a_single_peak_per_source(self):
        # The process-tree peak need not occur when a single Lean job is largest.
        samples = [(120, 100, 10), (230, 180, 10), (300, 140, 11),
                   (260, 200, 12), (120, 110, 13)]
        names = {10: "X.lean", 11: "Y.lean", 12: "Z.lean", 13: "lake"}
        with (patch("fcntl.flock"), patch("time.sleep"),
              patch.object(lean_memory, "available_kib", return_value=8192 * 1024),
              patch.object(lean_memory, "memory_kib",
                           side_effect=[(a * 1024, b * 1024, c) for a, b, c in samples]),
              patch.object(lean_memory, "process_label", side_effect=names.get),
              patch.object(lean_memory.subprocess, "Popen") as proc,
              redirect_stderr(io.StringIO()) as log):
            proc.return_value.poll.side_effect = [None] * len(samples) + [0, 0]
            proc.return_value.returncode = 0
            self.assertEqual(lean_memory.run(["lake", "build"], 6144, 6144, 1, top=2), 0)
        lines = log.getvalue().splitlines()
        self.assertEqual(lines[:2], ["Sampled Lean process 200.0 MiB Z.lean",
                                     "Sampled Lean process 180.0 MiB X.lean"])
        self.assertEqual(len(lines), 3)
        self.assertIn("300.0 MiB", lines[-1])
        self.assertIn("Y.lean (140.0 MiB)", lines[-1])

    def test_skip_before_launch(self):
        with (patch.object(lean_memory.subprocess, "Popen") as proc,
              patch.object(lean_memory, "available_kib", return_value=2048 * 1024),
              redirect_stderr(io.StringIO()) as log):
            with patch("fcntl.flock", side_effect=BlockingIOError):
                self.assertEqual(lean_memory.run(["lake", "build"], 6144, 6144, 1), 1)
                self.assertIn("Another guarded build", log.getvalue())
            with patch("fcntl.flock"):
                self.assertEqual(lean_memory.run(["lake", "build"], 6144, 6144, 1), 1)
                self.assertIn("build skipped", log.getvalue())
            proc.assert_not_called()

    def test_wait_checks_reserve_after_taking_lock(self):
        import fcntl

        with (patch("fcntl.flock") as lock,
              patch.object(lean_memory.subprocess, "Popen") as proc,
              patch.object(lean_memory, "available_kib") as available,
              redirect_stderr(io.StringIO()) as log):
            def after_lock():
                self.assertEqual(lock.call_args.args[1], fcntl.LOCK_EX)
                return 2048 * 1024

            available.side_effect = after_lock
            self.assertEqual(lean_memory.run(["lake", "build"], 5120, 6144, 1, wait=True), 1)
            self.assertIn("build skipped", log.getvalue())
            proc.assert_not_called()

    def test_counts_workers_from_all_threads_once(self):
        # The second worker exits halfway through sampling. File mappings are
        # excluded from the anonymous estimate, swapped pages are included.
        for pid, anon, swap in [(10, 20, 0), (11, 40, 30), (13, 60, 0), (15, 10, 0)]:
            path = self.root / str(pid)
            path.mkdir()
            (path / "status").write_text(
                f"RssAnon: {anon} kB\nRssFile: 4096 kB\nVmSwap: {swap} kB\n")
        for pid, tid, children in [(10, 10, "11 12"), (10, 14, "13 11"), (11, 11, "15")]:
            task = self.root / str(pid) / "task" / str(tid)
            task.mkdir(parents=True)
            (task / "children").write_text(children)
        with patch.object(lean_memory, "Path", return_value=self.root):
            self.assertEqual(lean_memory.memory_kib(10), (160, 70, 11))

    def test_watchdog_stops_only_the_started_group(self):
        for used, available, message in [
            (4096, 8192, "watchdog threshold 4096 MiB) near Test.lean"),
            (4220, 8192, "watchdog threshold 4096 MiB) near Test.lean"),
            (300, 6143, "Less than 6144 MiB available"),
        ]:
            with (self.subTest(used=used), patch("fcntl.flock"), patch("time.sleep"),
                  patch.object(lean_memory, "available_kib",
                               side_effect=[8192 * 1024, available * 1024]),
                  patch.object(lean_memory, "memory_kib",
                               return_value=(used * 1024, used * 1024, 47)),
                  patch.object(lean_memory, "process_label", return_value="Test.lean"),
                  patch.object(lean_memory.subprocess, "Popen") as start,
                  patch("os.killpg") as kill, redirect_stderr(io.StringIO()) as log):
                worker = start.return_value
                worker.pid = 46
                worker.poll.return_value = None
                self.assertEqual(lean_memory.run(["lake", "build"], 4096, 6144, 1), 1)
                self.assertIn(message, log.getvalue())
                self.assertTrue(start.call_args.kwargs["start_new_session"])
                self.assertEqual(kill.call_args_list,
                                 [call(46, signal.SIGTERM), call(46, signal.SIGKILL)])
                worker.wait.assert_called_once_with()

    def test_stop_reaps_an_already_exited_group(self):
        worker = Mock(pid=46)
        with patch("os.killpg", side_effect=ProcessLookupError):
            lean_memory.stop_group(worker)
        worker.wait.assert_called_once_with()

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
