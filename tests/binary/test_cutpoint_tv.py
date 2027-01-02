"""Linked loop proofs and independently checked counterexamples."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import cutpoint_tv as cp

FIXTURE = Path(__file__).with_name("cutpoint_tv.lean").read_text()
CLANG = shutil.which("clang-19") or "clang"
INDEX = """unsigned long sum(unsigned long *a, unsigned long n) {
  unsigned long s = 0;
  for (unsigned long i = 0; i < n; i++) s += a[i];
  return s;
}
"""


def compile_pair(work):
    ir = work / "sum.ll"
    elf = work / "sum"
    cc = [CLANG, "-target", "x86_64-linux-gnu"]
    subprocess.run([*cc, "-O1", "-S", "-emit-llvm", "-x", "c", "-", "-o", ir],
                   text=True, input=INDEX, check=True)
    # Feed the very same SSA into loop strength reduction. The cost switch
    # selects a pointer recurrence over x86 scaled-index addressing.
    subprocess.run([*cc, "-O2", "-mllvm", "-lsr-insns-cost=false", "-fno-vectorize",
                    "-fno-unroll-loops", "-nostdlib", "-no-pie", "-Wl,-e,sum", ir, "-o", elf],
                   check=True)
    row, = cp.extract_rows(elf, work, ["sum"])
    header, loads, _ = cp.tv.translated.layout(elf.read_bytes())
    cp.tv.prepare(elf, work, header, loads)
    return row


class ReductionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        cls.row = compile_pair(cls.work)

    def test_all_arrays_and_lengths(self):
        row = self.row
        seg = row["segment"]
        proof = "import ElfData\n" + FIXTURE + f"""
{row['body']}
example : fn_sum = Reduction.indexLoop := rfl
example : Reduction.code = ({row['chunks']} : Chunks) := by decide +kernel
theorem installed_sum : Installed binary Reduction.indexLoop {row['pc']} Reduction.code :=
  install (tab := {row['table']}) (slot := {row['slot']}) virtParsed virt{seg}Valid virt{seg}Mem
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem linked_sum : Reduction.AllArrays binary := Reduction.reduction installed_sum
#print axioms linked_sum
"""
        output = cp.tv.lean(proof, self.work)
        cp.check_axioms(output, "Reduction.reduction")
        cp.check_axioms(output, "linked_sum")

    def reject(self, index, replacement, field, old, new, *, back=False):
        chunks = list(self.row["chunks"])
        self.assertEqual(len(chunks[index]), len(replacement))
        chunks[index] = replacement
        # Only the counterexample uses concrete execution. Both graphs must
        # reach RET on [3, 7] before the observation can be compared.
        control = FIXTURE + f"""
def changed : Chunks := {chunks}
def mutantGraph := (Solver.Binary.lift (Solver.Binary.layout 0x401000 changed)).getD []
def input : X86.Cpu :=
  {{ rip := 0x401000, regs := {{ rdi := 128, rsi := 2, rbx := 91, rsp := 4096 }},
    mem := (({{}} : X86.Mem).writeSize .q 128 3).writeSize .q 136 7 }}

def witness (g : Solver.Binary.Graph) : Nat → X86.Cpu → Option X86.Val
  | 0, _ => none
  | n+1, a => do
    guard (!a.stopped)
    let some (_, .user i) := g.find? (fun b => b.1 == a.rip.toNat) | none
    let b := X86.step i a
    if i.op = .ret then
      guard (!b.stopped)
      return {field}
    witness g n b

theorem divergent :
    witness Reduction.graph 20 input = some {old} ∧
    witness mutantGraph 20 input = some {new} ∧
    ({old} : X86.Val) ≠ {new} := by decide +kernel

def obligation (xs : Chunks) : Prop :=
  ∀ g, Solver.Binary.lift (Solver.Binary.layout 0x401000 xs) = some g →
    Entry Reduction.indexLoop 0x401000 g Reduction.plan ∧ Back Reduction.indexLoop g Reduction.plan
theorem accepted : obligation Reduction.code := by
  intro g h
  rw [Reduction.decoded] at h
  cases h
  exact ⟨Reduction.establish, Reduction.preserve⟩
def changedObligation : Prop := obligation changed
#print axioms divergent
"""
        cp.check_axioms(cp.tv.lean(control, self.work), "divergent")
        # Independently retry the universal VC, then submit the original
        # certificate at the changed type directly to the kernel.
        goal = ("Back Reduction.indexLoop mutantGraph Reduction.plan" if back else
                "Entry Reduction.indexLoop 0x401000 mutantGraph Reduction.plan")
        refusal = control + f"""
example : {goal} := by
  intro a{" r" if back else ""}
  tv_reduce
  all_goals cutpoint_arith

open Lean Elab Command in
run_cmd do
  liftCoreM <| addDecl (.thmDecl {{
    name := `mutant
    levelParams := []
    type := mkConst ``changedObligation
    value := mkConst ``accepted }})
"""
        result = subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true",
                                 "--stdin"], input=refusal, cwd=ROOT, text=True, capture_output=True,
                                env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"))
        output = result.stdout + result.stderr
        self.assertGreater(result.returncode, 0, output)
        self.assertNotIn("excessive memory consumption", output.lower())
        self.assertNotIn("timeout", output.lower(), output)
        self.assertNotIn("recursion", output.lower(), output)
        self.assertRegex(output, r"unsolved goals|could not prove|invalid frame|unsupported path")
        self.assertIn("(kernel)", output)
        self.assertIn("type mismatch", output)
        self.assertIn("mutant", output)

    def test_stride(self):
        self.reject(5, [72, 131, 199, 4], "b.regs.rax", 10, 3 + (7 << 32))

    def test_exit_guard(self):
        self.reject(2, [117, 21], "b.regs.rax", 10, 0)

    def test_accumulator(self):
        self.reject(4, [72, 51, 7], "b.regs.rax", 10, 4, back=True)

    def test_saved_register(self):
        self.reject(4, [72, 139, 31], "b.regs.rbx", 91, 7, back=True)

    def test_memory_clobber(self):
        self.reject(4, [72, 137, 7], "b.mem.readSize .q 128", 3, 0)

    def test_backedge_target(self):
        self.reject(7, [117, 0], "b.regs.rax", 10, 3)


class CorpusTest(unittest.TestCase):
    def test_installed_loops(self):
        ledger = json.loads((ROOT / "docs/cutpoint-tv-ledger.json").read_text())
        self.assertEqual(ledger["frame"], cp.LEAF_FRAME)
        proved = set()
        for image in ledger["images"]:
            names = [row["symbol"] for row in image["functions"]]
            elf = Path(os.environ[image["elf"]]).resolve()
            ir = Path(os.environ[image["ir"]]).resolve()
            actual = list(cp.replay(elf, ir, names))
            self.assertEqual(actual, image["functions"])
            proved.update((image["elf"], row["entry"]) for row in actual)
        self.assertGreaterEqual(len(proved), 10)


if __name__ == "__main__":
    unittest.main()
