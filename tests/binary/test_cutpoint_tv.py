"""Linked loop proofs and independently checked counterexamples."""
import json
import os
from pathlib import Path
import shlex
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


def witness(field):
    return f"""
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
"""


def check_rejection(self, refusal, work):
    result = subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true",
                             "--stdin"], input=refusal, cwd=ROOT, text=True, capture_output=True,
                            env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1",
                                     LEAN_PATH=str(work)))
    output = result.stdout + result.stderr
    self.assertGreater(result.returncode, 0, output)
    self.assertNotIn("excessive memory consumption", output.lower())
    self.assertNotIn("timeout", output.lower(), output)
    self.assertNotIn("recursion", output.lower(), output)
    self.assertRegex(output, r"unsolved goals|could not prove|invalid frame|unsupported path")
    self.assertIn("(kernel)", output)
    self.assertIn("type mismatch", output)
    self.assertIn("mutant", output)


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

{witness(field)}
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
        check_rejection(self, refusal, self.work)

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


class LinkedListTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        elf = Path(os.environ["VMLINUX"]).resolve()
        ir = Path(os.environ["KIR"]).resolve()
        row, = cp.extract_rows(elf, ir, ["seq_hlist_start"])
        if row["reads"] != "plain":
            raise ValueError("list traversal requires ordinary loads")
        cls.row = row
        header, loads, _ = cp.tv.translated.layout(elf.read_bytes())
        cp.tv.prepare(elf, cls.work, header, loads)
        # The source theorem is private. Elaborate both fixtures in the same
        # module, checking both Fn values against the freshly extracted body.
        bench = (ROOT / "tests/summary/UnboundedBench.lean").read_text()
        cert = cp.source(row, *cp.propose(row))
        inputs = [bench, FIXTURE, cert]
        imports = dict.fromkeys(line for src in inputs for line in src.splitlines()
                                if line.startswith("import "))
        bodies = [line for src in inputs for line in src.splitlines()
                  if not line.startswith("import ")]
        cls.proof = "\n".join([*imports, *bodies]) + f"""
example : fn = UnboundedBench.fn_seq_hlist_start := rfl
example : fn = HList.fn_seq_hlist_start := rfl

def Certified (xs : Chunks) : Prop :=
  Universal binary fn {row['pc']} xs true none ∧ HList.Traversal binary {row['pc']}

theorem linked_seq_hlist_start : Certified code := by
  refine ⟨loop_refinement, HList.seq_hlist_start_binary loop_refinement ?_⟩
  intro h p n rep i m bytes backing
  apply UnboundedBench.traverse rep i m
  intro p q r load
  obtain ⟨_, aligned, localRead, _⟩ := backing p q r load
  exact ⟨aligned, localRead⟩

#print axioms linked_seq_hlist_start
"""

    def test_unbounded_linked_list(self):
        output = cp.tv.lean(self.proof, self.work)
        cp.check_axioms(output, "linked_seq_hlist_start")

    def reject(self, slot, replacement):
        row = self.row
        chunks = list(row["chunks"])
        self.assertEqual(len(chunks[slot]), len(replacement))
        chunks[slot] = replacement
        # A sentinel and one data node, queried just past the tail.
        control = self.proof + f"""
def changed : Chunks := {chunks}
def changedGraph := (Solver.Binary.lift (Solver.Binary.layout {row['pc']} changed)).getD []
def sampleList : X86.Cpu :=
  {{ rip := {row['pc']}, regs := {{ rdi := 128, rsi := 1, rsp := 4096 }},
    mem := (({{}} : X86.Mem).writeSize .q 128 256).writeSize .q 256 0 }}
{witness("b.regs.rax")}
theorem different :
    witness graph 24 sampleList = some 0 ∧
    witness changedGraph 24 sampleList = some 256 := by decide +kernel
#print axioms different
def altered := Certified changed
"""
        cp.check_axioms(cp.tv.lean(control, self.work), "different")
        refusal = control + f"""
example : Entry fn {row['pc']} changedGraph plan := by
  intro a
  tv_reduce
  all_goals cutpoint_arith

open Lean Elab Command in
run_cmd do
  liftCoreM <| addDecl (.thmDecl {{
    name := `mutant
    levelParams := []
    type := mkConst ``altered
    value := mkConst ``linked_seq_hlist_start }})
"""
        check_rejection(self, refusal, self.work)

    def test_wrong_decrement(self):
        self.reject(3, [72, 131, 238, 2])

    def test_inverted_latch(self):
        self.reject(8, [117, 237])


class CorpusTest(unittest.TestCase):
    def test_installed_loops(self):
        ledger = json.loads((ROOT / "docs/cutpoint-tv-ledger.json").read_text())
        self.assertEqual(ledger["frame"], cp.LEAF_FRAME)
        self.assertEqual(ledger["certificate"], "Solver.Certificate.CutpointTV.validate")
        commands = [shlex.split(cmd) for cmd in ledger["replay"]
                    if cmd.startswith("python3 solver/isa/cutpoint_tv.py ")]
        self.assertEqual(len(commands), len(ledger["images"]))
        proved = set()
        for image in ledger["images"]:
            names = [row["symbol"] for row in image["functions"]]
            elf = Path(os.environ[image["elf"]]).resolve()
            ir = Path(os.environ[image["ir"]]).resolve()
            command, = [cmd for cmd in commands if cmd[2] == "$" + image["elf"]]
            self.assertEqual(command[3:], ["$" + image["ir"], *names])
            actual = list(cp.replay(elf, ir, names, build_id=image["build_id"]))
            self.assertEqual(actual, image["functions"])
            proved.update((image["elf"], row["entry"]) for row in actual)
        self.assertEqual(len(proved), 30)
        rows = [row for image in ledger["images"] for row in image["functions"]]
        self.assertEqual(len(rows), 30)
        self.assertEqual(len({row["symbol"] for row in rows}), 30)
        self.assertEqual(sum(row["pointers"] in ("flat", "external") for row in rows), 19)
        self.assertEqual(sum(row["reads"] == "volatileAsPlain" for row in rows), 5)


if __name__ == "__main__":
    unittest.main()
