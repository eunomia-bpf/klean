"""A linked counter proof must depend on the image, not the proposal file."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import linked


class LinkedCounterTest(unittest.TestCase):
    def test_range(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            src = work / "leaf.ll"
            src.write_text('target triple = "x86_64-unknown-linux-gnu"\n'
                           'define i32 @identity(i32 %x) {\n  ret i32 %x\n}\n')
            elf = work / "leaf"
            subprocess.run(["clang", "-O2", "-nostdlib", "-no-pie", "-Wl,-e,identity",
                            src, "-o", elf], check=True)
            ranges = linked.inventory(elf)
            proposals, _, _ = linked.propose(elf, ranges, work / "spans")
            key, = (key for key in proposals if "identity" in ranges[key])
            chunks = proposals[key]
            row = dict(pc=hex(key[0]), size=key[1], widths=list(map(len, chunks)),
                       bytes=b"".join(chunks).hex())
            ledger = work / "proposals.jsonl"
            ledger.write_text((json.dumps(row) + "\n") * 2)

            def run(target):
                return subprocess.run([
                    sys.executable, ROOT / "solver/flow/linked_resource.py", elf,
                    "--ir", work, "--pack", ROOT / "tests/resource/preempt.toml",
                    "--resource", "pinned", "--ledger", ledger, "--work", work / target],
                    cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

            good = run("good")
            self.assertEqual(good.returncode, 0, good.stdout)
            report = json.loads((work / "good/counter.json").read_text())
            self.assertEqual(report["tiers"]["ClosedForProperty"], 1)
            self.assertEqual(report["receipts"][0]["symbol"], "identity")

            # A different, individually valid graph at the same slot and size.
            row.update(bytes="c3" * key[1], widths=[1] * key[1])
            ledger.write_text(json.dumps(row) + "\n")
            bad = run("bad")
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("false", bad.stdout)
            self.assertFalse((work / "bad/counter.json").exists())


if __name__ == "__main__":
    unittest.main()
