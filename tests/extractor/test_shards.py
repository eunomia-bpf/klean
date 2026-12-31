"""Recovery and audit checks for local Flow certificates."""
from collections import Counter
from contextlib import closing, redirect_stderr
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
import cache as cache


def item(name, exit_state=None):
    cfg = dict(n=1, entry=0, edges=[], actions=[(0, "ret")])
    return name, "unit.ll", name, [cfg, [[]], [], exit_state or []]


def replay(chunks, jobs):
    stats = Counter()
    with closing(sqlite3.connect(":memory:")) as db:
        db.execute("CREATE TABLE checked (id TEXT PRIMARY KEY)")
        cache.check_shards(db, iter(chunks), jobs, stats)
        return stats, {row[0] for row in db.execute("SELECT id FROM checked")}


class ShardTest(unittest.TestCase):
    def test_failed_batch_caches_only_independent_successes(self):
        chunk = [item("before"), item("wrong", ["extra"]), item("after")]
        with tempfile.TemporaryFile(mode="w+") as err, redirect_stderr(err):
            stats, checked = replay([chunk], 1)
            err.seek(0)
            log = err.read()
        self.assertEqual(checked, {"before", "after"})
        self.assertEqual(stats, Counter(shards=4, retry_shards=3, failed_shards=1, checked=2))
        self.assertIn("unchecked cert_0: unit.ll wrong", log)
        self.assertEqual(log.count("unchecked cert_"), 1)

    def test_gate_checks_each_declaration(self):
        # Successful elaboration alone is insufficient to issue a receipt.
        for last in ("", "def cert_1 : True := trivial"):
            with self.subTest(last=last), tempfile.TemporaryFile(mode="w+") as err:
                code = "theorem cert_0 : True := trivial\n" + last
                with redirect_stderr(err), self.assertRaises(subprocess.CalledProcessError):
                    cache.run_lean(code, 2, 3328)
                err.seek(0)
                self.assertIn("missing certificate cert_1", err.read())

    def test_retry_budget(self):
        active = 0
        lock = threading.Lock()
        overlap = threading.Barrier(2)
        attempts = Counter()

        def verify(chunk, memory):
            nonlocal active
            names = tuple(x[2] for x in chunk)
            with lock:
                active += memory
                self.assertLessEqual(active, 6656)
                attempts[names, memory] += 1
            try:
                if len(chunk) > 1:
                    overlap.wait(timeout=5)
                    raise subprocess.CalledProcessError(1, "lean")
                if names[0] == "large" and memory == 3328:
                    raise subprocess.CalledProcessError(1, "lean")
            finally:
                with lock:
                    active -= memory

        chunks = [[item("small"), item("large")], [item("b"), item("c")], [item("tail")]]
        with patch.object(cache, "verify", verify):
            stats, checked = replay(chunks, 2)
        self.assertEqual(checked, {"small", "large", "b", "c", "tail"})
        self.assertEqual(stats, Counter(shards=8, retry_shards=5, checked=5))
        self.assertEqual(attempts[("large",), 3328], 1)
        self.assertEqual(attempts[("large",), 6656], 1)

    def test_audit_invalidates_older_receipts(self):
        with patch.object(cache, "checker_id", return_value="previous"):
            current = cache.audited_checker_id()
            self.assertNotEqual(current, "previous")
            with patch.object(cache, "AUDIT", cache.AUDIT + "\n"):
                self.assertNotEqual(current, cache.audited_checker_id())


if __name__ == "__main__":
    unittest.main()
