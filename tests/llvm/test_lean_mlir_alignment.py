"""Replay universal LLVM correspondence against a pinned external source snapshot."""
import os
from pathlib import Path
import subprocess
import unittest
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
REV = "b8c4a771319a044854a4bbb49b8821381ef86ff8"
LEAN = ["lake", "env", "lean", "-j1", "-M4096", "-D", "warningAsError=true", "--stdin"]


def replay(source):
    return subprocess.run(LEAN, input=source, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,
                          env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"))


def upstream():
    # Read Git objects, never the checkout's mutable working files. No source is
    # installed into the project or its Lake package cache.
    def read(path):
        repo = os.environ.get("LEAN_MLIR_REF")
        if repo:
            return subprocess.check_output(["git", "-C", repo, "show", f"{REV}:{path}"],
                                           text=True)
        url = f"https://raw.githubusercontent.com/opencompl/lean-mlir/{REV}/{path}"
        with urllib.request.urlopen(url) as response:
            return response.read().decode()

    def lines(src, *ranges):
        return "\n".join("\n".join(src.splitlines()[i-1:j]) for i, j in ranges)

    base = "LeanMLIR/LeanMLIR/"
    ref = read(base + "Framework/Refinement.lean")
    poison = read(base + "Util/Poison.lean")
    std = read("SSA/Projects/InstCombine/ForStd.lean")
    llvm = read(base + "Dialects/LLVM/Semantics.lean")
    # Keep the declarations themselves. Exclude the nightly tactic imports,
    # simp attributes, printing instances and proofs that depend on Mathlib.
    ops = lines(llvm,
                (68, 69), (75, 78), (85, 86), (91, 93), (96, 102), (110, 111), (117, 120),
                (128, 129), (134, 137), (140, 148), (156, 157), (163, 171), (185, 186),
                (192, 201), (209, 213), (215, 217), (220, 226), (246, 250), (262, 268),
                (286, 290), (293, 296), (348, 352), (355, 358), (370, 373), (377, 386),
                (399, 402), (405, 411), (423, 426), (429, 435), (441, 456), (491, 502),
                (526, 527), (542, 545), (597, 598), (601, 612), (615, 616), (619, 625),
                (627, 628), (631, 633))
    return "\n".join([
        lines(llvm, (1, 3)), "import Solver.Llvm.UpstreamBridge", "import Solver.AxiomGate",
        lines(ref, (24, 34), (43, 47)), "@[instance_reducible]", lines(ref, (58, 59)),
        lines(poison, (18, 26), (70, 74), (154, 164)), "end Refinement", "end PoisonOr",
        "namespace BitVec", lines(std, (8, 20), (79, 79)), "end BitVec",
        lines(llvm, (14, 16), (20, 26)), "@[reducible]", lines(llvm, (27, 27)), ops, "end LLVM", "",
    ])


ALIGN = """
open Klean.Llvm Klean.Llvm.Upstream InstCombine
namespace Alignment
variable {w : Nat}

def toScalar (a : LLVM.IntW w) := scalar a.toOption

theorem below (a b : PoisonOr (BitVec w)) :
    Poison.Below (scalar a.toOption) (scalar b.toOption) ↔ a ⊑ b := by
  rw [refinement]
  constructor
  · rcases a with ⟨_ | x⟩
    · exact fun _ => .poisonLeft
    · rcases b with ⟨_ | y⟩
      · simp
      · simp
        intro h
        exact .bothValues h
  · intro h
    cases h with
    | poisonLeft => exact .inl rfl
    | bothValues eq => cases (show _ = _ from eq); exact .inr rfl

def dispatch (op : BinOp) (f : Flags) (x y : LLVM.IntW w) : LLVM.IntW w :=
  match op with
  | .add => LLVM.add x y ⟨f.nsw, f.nuw⟩
  | .sub => LLVM.sub x y ⟨f.nsw, f.nuw⟩
  | .mul => LLVM.mul x y ⟨f.nsw, f.nuw⟩
  | .and => LLVM.and x y
  | .or => LLVM.or x y ⟨f.disjoint⟩
  | .xor => LLVM.xor x y
  | .shl => LLVM.shl x y ⟨f.nsw, f.nuw⟩
  | .lshr => LLVM.lshr x y ⟨f.exact⟩
  | .ashr => LLVM.ashr x y ⟨f.exact⟩
  | .udiv => LLVM.udiv x y ⟨f.exact⟩
  | .sdiv => LLVM.sdiv x y ⟨f.exact⟩
  | .urem => LLVM.urem x y
  | .srem => LLVM.srem x y

private theorem bindValue {α β : Type} (a : α) (f : α → PoisonOr β) :
    (PoisonOr.value a >>= f) = f a := rfl

private theorem projectIf (p : Prop) [Decidable p] (x y : PoisonOr (BitVec w)) :
    (if p then x else y).toOption.map BitVec.toNat =
    if p then x.toOption.map BitVec.toNat else y.toOption.map BitVec.toNat := by
  split <;> rfl

private theorem scalarIf (p : Prop) [Decidable p] (x y : LLVM.IntW w) :
    toScalar (if p then x else y) = if p then toScalar x else toScalar y := by
  split <;> rfl

private theorem overshift (b : BitVec w) : b ≥ (w : BitVec w) ↔ b.toNat ≥ w := by
  change w % 2^w ≤ b.toNat ↔ w ≤ b.toNat
  rw [Nat.mod_eq_of_lt Nat.lt_two_pow_self]

theorem bin (op : BinOp) (f : Flags) (x y : LLVM.IntW w) :
    (evalBinary op f w (toScalar x) (toScalar y)).bind Scalar.concrete =
      (dispatch op f x y).toOption.map BitVec.toNat := by
  rcases x with ⟨_ | a⟩ <;> rcases y with ⟨_ | b⟩
  · cases op <;> rfl
  · cases op <;> first | rfl | (simp [evalBinary, toScalar, scalar]; split <;> rfl)
  · cases op <;> rfl
  · change (evalBinary op f w (.word a.toNat) (.word b.toNat)).bind Scalar.concrete =
      (dispatch op f (.value a) (.value b)).toOption.map BitVec.toNat
    rw [binary]
    cases op <;>
      simp only [dispatch, LLVM.and, LLVM.or, LLVM.xor, LLVM.add, LLVM.sub, LLVM.mul,
        LLVM.shl, LLVM.lshr, LLVM.ashr, LLVM.udiv, LLVM.sdiv, LLVM.urem, LLVM.srem,
        bindValue, LLVM.shl?, LLVM.lshr?, LLVM.ashr?, LLVM.udiv?, LLVM.sdiv?, LLVM.urem?,
        LLVM.srem?, projectIf, overshift] <;> rfl

-- Upstream has one bottom. Preserve the distinction between deferred poison
-- and immediate failure until the boundary, including for poisoned operands.
theorem outcome (op : BinOp) (f : Flags) (x y : LLVM.IntW w) :
    (evalBinary op f w (toScalar x) (toScalar y)).getD .poison =
      toScalar (dispatch op f x y) := by
  have h := bin op f x y
  generalize evalBinary op f w (toScalar x) (toScalar y) = res at *
  generalize dispatch op f x y = out at *
  rcases out with ⟨_ | v⟩ <;> rcases res with _ | (_ | _) <;>
    simp [toScalar, scalar, Scalar.concrete] at h ⊢ <;> assumption

def pred : IcmpPred → LLVM.IntPred
  | .eq => .eq
  | .ne => .ne
  | .ult => .ult
  | .ule => .ule
  | .ugt => .ugt
  | .uge => .uge
  | .slt => .slt
  | .sle => .sle
  | .sgt => .sgt
  | .sge => .sge

theorem icmp (p : IcmpPred) (x y : BitVec w) :
    (LLVM.icmp (pred p) (.value x) (.value y)).toOption =
      some (BitVec.ofBool (compareInt p w x.toNat y.toNat)) := by
  rw [Upstream.compare]
  cases p <;> rfl

theorem compareInstr (r : Rt) (n : Option String) (p : IcmpPred) (a b : Val)
    (hw : w ≠ 0) (x y : LLVM.IntW w)
    (ha : evalScalar r w a = some (toScalar x)) (hb : evalScalar r w b = some (toScalar y)) :
    applyInstr r n (.icmp p (.int w) a b) =
      some (r.bindResult n (toScalar (LLVM.icmp (pred p) x y))) := by
  simp only [applyInstr, IcmpType.beq_zero, IcmpType.bits, beq_iff_eq, hw, ↓reduceIte,
    ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rcases x with ⟨_ | u⟩ <;> rcases y with ⟨_ | v⟩ <;> try rfl
  change some (r.bindResult n (.word (if compareWords r.ptrOrder p (.int w)
      u.toNat v.toNat then 1 else 0))) =
    some (r.bindResult n (scalar (LLVM.icmp (pred p) (.value u) (.value v)).toOption))
  rw [icmp]
  simp only [compareWords, beq_iff_eq, hw, ↓reduceIte, scalar, Option.map_some,
    Option.getD_some, BitVec.toNat_ofBool]
  cases compareInt p w u.toNat v.toNat <;> rfl

theorem selectArm (r : Rt) (n : Option String) (ty : Ty) (c a b : Val)
    (cond : LLVM.IntW 1) (x y : LLVM.IntW w)
    (hc : evalScalar r 1 c = some (toScalar cond))
    (ha : evalScalar r ty.bits a = some (toScalar x))
    (hb : evalScalar r ty.bits b = some (toScalar y)) :
    applyInstr r n (.select c ty a b) =
      some (r.bindResult n (toScalar (LLVM.select cond x y))) := by
  rw [Upstream.select r n c a b ty cond.toOption _ _ hc ha hb]
  rcases cond with ⟨_ | bit⟩
  · rfl
  · change some (r.bindResult n (if bit = 1#1 then _ else _)) =
      some (r.bindResult n (toScalar (if bit = 1#1 then x else y)))
    split <;> rfl

theorem extend (r : Rt) (n : Option String) (a : Val) (tw : Nat) (x : LLVM.IntW w)
    (hx : evalScalar r w a = some (toScalar x)) :
    applyInstr r n (.sext w tw a) = some (r.bindResult n (toScalar (LLVM.sext tw x))) := by
  rw [Upstream.sext r n a tw x.toOption hx]
  rcases x with ⟨_ | _⟩ <;> rfl

theorem zeroExtend (tw : Nat) (flag : Bool) (x : LLVM.IntW w) :
    evalZext w tw flag (toScalar x) = toScalar (LLVM.zext tw x ⟨flag⟩) := by
  rcases x with ⟨_ | a⟩
  · cases flag <;> rfl
  · change evalZext w tw flag (.word a.toNat) = _
    rw [Upstream.zext]
    change _ = toScalar (if flag ∧ a.msb then .poison else LLVM.zext? tw a)
    simp only [scalarIf]
    rfl

theorem truncate (tw : Nat) (h : tw ≤ w) (f : Flags) (x : LLVM.IntW w) :
    evalTrunc w tw f (toScalar x) = toScalar (LLVM.trunc tw x ⟨f.nsw, f.nuw⟩) := by
  rcases x with ⟨_ | a⟩
  · rfl
  · change evalTrunc w tw f (.word a.toNat) = _
    rw [Upstream.trunc tw h]
    change _ = toScalar (if f.nsw ∧ (a.truncate tw).signExtend w ≠ a then .poison else
      if f.nuw ∧ (a.truncate tw).zeroExtend w ≠ a then .poison else LLVM.trunc? tw a)
    simp only [scalarIf]
    rfl

open Lean in
run_meta do
  let bad := Klean.badAxiomsOf (← getEnv)
    [``below, ``bin, ``outcome, ``icmp, ``compareInstr, ``selectArm, ``extend, ``zeroExtend, ``truncate]
  unless bad.isEmpty do throwError "unexpected axioms: {bad}"
end Alignment
"""

# Each replacement is well-typed. Submit the valid proof with the altered
# proposition directly to the kernel, after replaying all controls separately.
CASES = {
    "signed_wrap": ("evalBinary .add {nsw := true} 8 (.word 127) (.word 1)",
                    "some .poison", "some (.word 128)"),
    "unsigned_wrap": ("evalBinary .sub {nuw := true} 8 (.word 0) (.word 1)",
                      "some .poison", "some (.word 255)"),
    "overshift": ("evalBinary .shl {} 8 (.word 1) (.word 8)", "some .poison", "some (.word 0)"),
    "signed_min": ("evalBinary .sdiv {} 8 (.word 128) (.word 255)", "none", "some (.word 128)"),
    "i1_poison": ("evalBinary .sdiv {} 1 .poison (.word 1)", "some .poison", "none"),
    "signed_order": ("compareInt .slt 8 255 1", "true", "compareInt .ult 8 255 1"),
    "exact": ("evalBinary .udiv {exact := true} 8 (.word 7) (.word 2)",
              "some .poison", "some (.word 3)"),
    "disjoint": ("evalBinary .or {disjoint := true} 8 (.word 3) (.word 2)",
                 "some .poison", "some (.word 3)"),
    "nneg": ("evalZext 8 32 true (.word 128)", ".poison", ".word 128"),
}

CONTROLS = """
import Solver.Llvm.Poison
import Lean
open Lean Klean.Llvm
theorem ok_direction : Poison.Below .poison (.word 1) := .inl rfl
def bad_direction : Prop := Poison.Below (.word 1) .poison
example : evalBinary .sdiv {} 1 (.word 1) (.word 1) = some (.word 1) := rfl
example : evalBinary .srem {} 1 (.word 1) (.word 1) = some (.word 0) := rfl
example : ((applyInstr {mem := Mem.empty, args := [513]} (some "v")
    (.sext 8 32 (.arg 0))).bind (·.get "v")) = some (.word 1) := rfl
"""


class AlignmentTest(unittest.TestCase):
    def test_correspondence(self):
        result = replay(upstream() + ALIGN)
        self.assertEqual(result.returncode, 0, result.stdout)

    @classmethod
    def setUpClass(cls):
        controls = CONTROLS
        for name, (expression, good, bad) in CASES.items():
            controls += f"theorem ok_{name} : {expression} = {good} := rfl\n"
            controls += f"def bad_{name} : Prop := {expression} = {bad}\n"
        valid = replay(controls)
        if valid.returncode:
            raise AssertionError(valid.stdout)
        names = ["direction", *CASES]
        mutations = "".join(f"""
run_meta do
  addDecl (.thmDecl {{
    name := `reject_{name}
    levelParams := []
    type := mkConst ``bad_{name}
    value := mkConst ``ok_{name} }})
""" for name in names)
        cls.rejected = replay(controls + mutations)

    def rejection(self, name):
        result = self.rejected
        log = result.stdout
        self.assertEqual(result.returncode, 1, log)
        self.assertNotRegex(log.lower(), r"out of memory|oom|killed|heartbeat|stack overflow|panic")
        self.assertEqual(log.count("error:"), len(CASES) + 1, log)
        self.assertIn(f"error: (kernel) declaration type mismatch, 'reject_{name}'", log)

    def test_reject_direction(self):
        self.rejection("direction")

    def test_reject_signed_wrap(self):
        self.rejection("signed_wrap")

    def test_reject_unsigned_wrap(self):
        self.rejection("unsigned_wrap")

    def test_reject_overshift(self):
        self.rejection("overshift")

    def test_reject_signed_min(self):
        self.rejection("signed_min")

    def test_reject_i1_poison(self):
        self.rejection("i1_poison")

    def test_reject_signed_order(self):
        self.rejection("signed_order")

    def test_reject_exact(self):
        self.rejection("exact")

    def test_reject_disjoint(self):
        self.rejection("disjoint")

    def test_reject_nneg(self):
        self.rejection("nneg")


if __name__ == "__main__":
    unittest.main()
