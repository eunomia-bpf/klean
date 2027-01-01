"""Compile a real pair and reject a stale SSA branch or a displaced DEC."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
import linked_counter


IR = '''\
target triple = "x86_64-pc-linux-gnu"
@depth = dso_local global i64 0
declare void @llvm.assume(i1)
define void @invoke_pair() {
entry:
  call void asm "incq %gs:$0", "=*m,*m,~{dirflag},~{fpsr},~{flags}"(ptr nonnull elementtype(i64) @depth, ptr nonnull elementtype(i64) @depth)
  %z = call i8 asm sideeffect "decq %gs:$0", "=*m,={@cce},*m,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr nonnull elementtype(i64) @depth, ptr nonnull elementtype(i64) @depth)
  %valid = icmp ult i8 %z, 2
  call void @llvm.assume(i1 %valid)
  %flag = trunc i8 %z to i1
  br i1 %flag, label %cold, label %done, !prof !0
cold:
  call void asm sideeffect "nop", "~{memory}"()
  br label %done
done:
  ret void
}
!0 = !{!"branch_weights", i32 1, i32 2000}
!llvm.module.flags = !{!1}
!1 = !{i32 4, !"cf-protection-branch", i32 1}
'''


class CounterTest(unittest.TestCase):
    def test_pair(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src, elf, pack = root / "pair.ll", root / "pair", root / "pair.toml"
            src.write_text(IR)
            spec = (ROOT / "tests/extractor/preempt.toml").read_text()
            pack.write_text(spec.replace("__preempt_count", "depth"))
            subprocess.run(["clang", "-O2", "-fPIE", "-no-pie", "-nostdlib", "-Wl,-e,invoke_pair",
                            src, "-o", elf], check=True)
            work = root / "out"

            def run():
                return subprocess.run([sys.executable, ROOT / "solver/flow/linked_counter.py",
                                       elf, "--ir", root, "--pack", pack, "--work", work],
                                      cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                      stderr=subprocess.STDOUT)

            good = run()
            self.assertEqual(good.returncode, 0, good.stdout)
            report = json.loads((work / "counter.json").read_text())
            self.assertEqual(report["tiers"]["ClosedForProperty"], 1)
            receipt, = report["receipts"]
            self.assertEqual(receipt["symbol"], "invoke_pair")
            self.assertEqual(receipt["counter"], "depth")
            # The checked proof also carries the two counter actions under preemption.
            self.assertIn("LinkedCounter.preempt ", (work / "Counter.lean").read_text())

            # A same-shaped CFG with the cold and fast successors reversed.
            src.write_text(IR.replace("label %cold, label %done", "label %done, label %cold"))
            rules = linked_counter.summary.load_pack(pack)
            self.assertEqual(linked_counter.candidates(root, rules), (1, []))
            src.write_text(IR)

            # Change only the displacement. The partition and opcode still match.
            raw = bytearray(elf.read_bytes())
            raw[raw.index(bytes.fromhex(receipt["bytes"])) + 16] ^= 1
            elf.write_bytes(raw)
            bad = run()
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("false", bad.stdout)
            self.assertFalse((work / "counter.json").exists())


if __name__ == "__main__":
    unittest.main()
