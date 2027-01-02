"""Live Clang → Spacer → Lean replay, including rejected proof terms."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "solver/flow"), str(ROOT / "solver/isa")]
import cutpoint_tv as cp
import z3_proposer as zp
from reduced_product import Span, extract


SCALAR = """
unsigned walk(unsigned *a) {
 unsigned i=0;
 do {a[i]=i; ++i;} while(i<16);
 return i;
}
unsigned long_range(void) {
 unsigned i=0;
 do {++i;} while(i<1000000);
 return i;
}
unsigned acc(void) {
 unsigned s=0;
 do {s+=3;} while(s<10);
 return s;
}
unsigned guarded(unsigned n) {
 unsigned i=2;
 if(n>0) do {++i;} while(i<12);
 return i;
}
unsigned bug(unsigned n) {
 if (!n) return 0;
 unsigned i=0;
 do {++i;} while(i<=16);
 return i;
}
"""
REDUCTION = """
unsigned long reduce(unsigned long *a, unsigned long n) {
    unsigned long s = 0;
    for (unsigned long i = 0; i < n; i++) s += a[i];
    return s;
}
"""
CLANG = shutil.which("clang-19") or "clang"


def functions():
    # Promote stack slots without letting the optimizer replace loops by constants.
    ir = subprocess.check_output([CLANG, "-O1", "-Xclang", "-disable-llvm-passes",
                                  "-fno-discard-value-names", "-emit-llvm", "-S",
                                  "-x", "c", "-", "-o", "-"], input=SCALAR, text=True)
    ssa = subprocess.check_output([shutil.which("opt-19") or "opt", "-S",
                                   "-passes=mem2reg,simplifycfg,instcombine", "-o", "-"],
                                  input=ir, text=True)
    return {fn["name"]: fn for fn in extract.iter_functions(ssa)}


def linked(work):
    ir, elf = work / "input.ll", work / "input"
    cc = [CLANG, "-target", "x86_64-linux-gnu"]
    subprocess.run([*cc, "-O1", "-S", "-emit-llvm", "-x", "c", "-", "-o", ir],
                   input=REDUCTION, text=True, check=True)
    subprocess.run([*cc, "-O2", "-mllvm", "-lsr-insns-cost=false", "-fno-vectorize",
                    "-fno-unroll-loops", "-nostdlib", "-no-pie", "-Wl,-e,reduce",
                    ir, "-o", elf], check=True)
    row, = cp.extract_rows(elf, work, ["reduce"])
    header, loads, _ = cp.tv.translated.layout(elf.read_bytes())
    cp.tv.prepare(elf, work, header, loads)
    return row


# Submit the proposed proof directly to the kernel as well. An elaborator
# error, missing import or resource failure cannot satisfy this assertion.
def reject(test, source, proof, work=None):
    source = "import Lean.Elab.Command\n" + source + f"""
open Lean Elab Command in
run_cmd do
  liftCoreM <| addDecl (.thmDecl {{
    name := `forged
    levelParams := []
    type := mkConst ``obligation
    value := mkConst ``{proof} }})
"""
    with test.assertRaises(subprocess.CalledProcessError) as failed:
        zp.replay(source, "forged", work)
    proc = failed.exception
    test.assertGreater(proc.returncode, 0, proc.output)
    test.assertNotRegex(proc.output.lower(), "excessive memory consumption|timeout|recursion|out of memory")
    test.assertIn("(kernel)", proc.output)
    test.assertIn("type mismatch", proc.output)
    test.assertIn("forged", proc.output)
    if work is None:
        test.assertEqual(proc.output.count("error:"), 1, proc.output)
    else:
        test.assertRegex(proc.output, "unsolved goals|could not prove")


class Intervals(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fn = functions()
        cls.guard = zp.verify(cls.fn["guarded"], Span(2, 12))

    def test_array_walk(self):
        fn = self.fn["walk"]
        self.assertTrue(any(i["op"] == "gep" for _, body in fn["blocks"] for i in body))
        p = zp.verify(fn, Span(16, 16))
        self.assertEqual(p.cuts["do.body", "do.body"]["%inc"], Span(1, 15))

    def test_large_range(self):
        p = zp.verify(self.fn["long_range"], Span(1000000, 1000000))
        self.assertEqual(p.cuts["do.body", "do.body"]["%inc"], Span(1, 999999))

    def test_accumulator(self):
        p = zp.verify(self.fn["acc"], Span(10, 12))
        self.assertEqual(p.cuts["do.body", "do.body"]["%add"], Span(3, 9))

    def test_guarded_counter(self):
        self.assertEqual(self.guard.cuts["do.body", "do.body"]["%inc"], Span(3, 11))

    def test_inductive_bound(self):
        zp.replay(self.guard.step_source(self.fn["guarded"]), "bounded")

    def test_off_by_one(self):
        fn = self.fn["bug"]
        p = zp.verify(fn, Span(0, 16))
        self.assertIsInstance(p, zp.Witness)
        self.assertGreater(p.args[0], 0)
        self.assertEqual(p.result, 17)
        # Even the concrete specialization of the purported upper bound fails.
        reject(self, p.source(fn) + f"""
def obligation : Prop := (runEntry fn_bug {p.blocks} {p.args}).getD 0 ≤ 16
theorem claimed : 16 ≤ (16 : Nat) := Nat.le_refl _
""", "claimed")

    def refused(self, proposal, fn=None):
        source = proposal.source(fn or self.fn["guarded"]).split("theorem checked")[0]
        reject(self, source + """
theorem rejected : checkTable [row] = false := by decide +kernel
#print axioms rejected
def obligation : Prop := checkTable [row] = true
theorem claimed : true = true := rfl
""", "claimed")

    def test_wrong_upper_bound(self):
        self.refused(replace(self.guard, post=Span(2, 11)))

    def test_noninductive(self):
        p = deepcopy(self.guard)
        p.cuts["do.body", "do.body"]["%inc"] = Span(3, 10)
        self.refused(p)

    def test_wrong_exit_guard(self):
        fn = deepcopy(self.fn["guarded"])
        term = dict(fn["blocks"])["do.body"][-1]
        term["t"], term["f"] = term["f"], term["t"]
        self.refused(self.guard, fn)

    def test_forged_initial_bound(self):
        p = deepcopy(self.guard)
        p.cuts[zp.ENTRY]["%n"] = Span(1, 12)
        self.refused(p)

    def test_swapped_variable(self):
        p = deepcopy(self.guard)
        env = p.cuts["do.body", "do.body"]
        env["%cmp1"] = env.pop("%inc")
        self.refused(p)


class PointerIV(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        cls.row = linked(cls.work)
        cls.plan = zp.verify_affine(cls.row, cls.work)

    def test_affine(self):
        self.assertEqual(self.plan.stride, 8)

    def test_wrong_stride(self):
        good = self.plan.source(self.row)
        bad = replace(self.plan, stride=4).source(self.row)
        plan = bad[bad.index("def plan"):bad.index("theorem establish")]
        source = good + plan.replace("def plan", "def changed") + f"""
def obligation : Prop := Entry fn {self.row['pc']} graph changed
example : obligation := by
  unfold obligation
  intro a
  tv_reduce
  all_goals cutpoint_arith
"""
        reject(self, source, "establish", self.work)


if __name__ == "__main__":
    unittest.main()
