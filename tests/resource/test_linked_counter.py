"""Replay linked guarded counters and reject stale SSA, branches and data addresses."""
import json
import os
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


# The taken data branch skips an unproved operation. Both load results
# are live across the update, and the final arithmetic follows DEC.
ROUTED = IR[IR.index("define"):IR.index("!0 =")].replace(
    "void @invoke_pair()", "i64 @read_pair(ptr %p)").replace(
    "  %z =", """  %v = load volatile i64, ptr %p
  %empty = icmp eq i64 %v, 0
  br i1 %empty, label %release, label %slow, !prof !2
slow:
  store volatile i64 0, ptr %p
  br label %release
release:
  %next = getelementptr i64, ptr %p, i64 1
  %w = load volatile i64, ptr %next
  %z =""").replace("ret void", """%sum = add i64 %v, %w
  ret i64 %sum""") + '!2 = !{!"branch_weights", i32 1, i32 2000}\n'


class CounterTest(unittest.TestCase):
    def test_pair(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src, elf, pack = root / "pair.ll", root / "pair", root / "pair.toml"
            src.write_text(IR + ROUTED)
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
            self.assertEqual(report["tiers"]["ClosedForProperty"], 2)
            receipt, routed = report["receipts"]
            self.assertEqual(receipt["symbol"], "invoke_pair")
            self.assertEqual(receipt["counter"], "depth")
            # The checked proof also carries the two counter actions under preemption.
            self.assertIn("LinkedCounter.preempt ", (work / "Counter.lean").read_text())

            self.assertEqual(routed["symbol"], "read_pair")
            self.assertEqual(routed["blocks"], [[0, 2], [4]])
            self.assertEqual(routed["witness"], [0, []])
            self.assertEqual(routed["residual"], [])
            pcs = [int(pc, 16) for pc in routed["pcs"]]
            self.assertTrue(any(a + size != b for a, size, b in zip(pcs, routed["lengths"], pcs[1:])))
            self.assertEqual(len(bytes.fromhex(routed["bytes"])), sum(routed["lengths"]))

            # Force the other edge in the sample only. The kernel must
            # reject the resulting empty witness for the proposed walk.
            proof = (work / "Counter.lean").read_text()
            wrong = work / "Wrong.lean"
            wrong.write_text(proof.replace(" 0 []) (by decide +kernel)",
                                           " 0 [(0, 1)]) (by decide +kernel)"))
            rejected = subprocess.run(["lake", "env", "lean", wrong], cwd=ROOT,
                                      env=dict(os.environ, LEAN_PATH=str(work)), text=True,
                                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertNotEqual(rejected.returncode, 0)
            self.assertIn("false", rejected.stdout)

            # A same-shaped CFG with the cold and fast successors reversed.
            src.write_text(IR.replace("label %cold, label %done", "label %done, label %cold"))
            rules = linked_counter.summary.load_pack(pack)
            self.assertEqual(linked_counter.candidates(root, rules), (1, []))
            src.write_text(IR + ROUTED.replace("icmp eq i64", "icmp ne i64"))
            _, rows = linked_counter.candidates(root, rules)
            _, (_, _, paths) = next(item for item in rows if item[0]["name"] == "read_pair")
            table = linked_counter.instructions(elf)
            fn = dict(addr=pcs[0], size=routed["size"])
            self.assertNotIn(pcs, [p for p, _, _ in linked_counter.plans(table, fn, paths)])

            # Changing a load into a store must not earn a scalar frame.
            src.write_text(IR + ROUTED)
            pristine = elf.read_bytes()
            raw = bytearray(pristine)
            start = raw.index(bytes.fromhex(routed["bytes"])[:12])
            load = raw.index(bytes.fromhex("488b"), start)
            raw[load + 1] = 0x89
            elf.write_bytes(raw)
            changed = run()
            self.assertEqual(changed.returncode, 0, changed.stdout)
            reduced = json.loads((work / "counter.json").read_text())
            self.assertEqual([r["symbol"] for r in reduced["receipts"]], ["invoke_pair"])
            elf.write_bytes(pristine)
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
