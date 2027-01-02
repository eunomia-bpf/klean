"""Negative soundness tests for the reduced-product certificate checker
(`Klean.Llvm.Reduced.checkPlan`) the other negative suites do not pin: the
`digits`-style plans in `test_negative_loop_bound.py` exercise the
inductive-bound checker, but the reduced-product fixed point that
`ReducedProduct.cuts` proposes is never tampered here. The counting loop
below (0, then +1 while `next < 10`) gets cuts from the search; widening
the back-edge cut, moving the exit cut, shifting the entry seed, or
dropping a cut must make the Lean checker reject the *honest* function
with the tampered cuts, while the untampered cuts are accepted. The
`post` is part of the witness: with `post := none` the exit cut is only
an admission, so an exit-cut tamper is pinned against
`post := some ⟨10, 10⟩`, where the false arm of the guard is exact. The
witness form (`= true` / `= false` by kernel-checked decide) keeps a
process failure from passing as a rejection."""

import sys
import unittest
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K
import cache
import reduced_product as rp


def parse(src):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n' + src)[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def witness(fn, cuts, post, expect):
    code = ["import Solver.Llvm.ReducedProduct\n", rp.HEADER,
            f"namespace Input0\n{emit(fn)}\nend Input0\n",
            f"theorem cert_0 : Klean.Llvm.Reduced.checkPlan "
            f"Input0.fn_{K.lean_symbol(fn['name'])} "
            f"{{ cuts := {cuts}.toArray, post := {post}, bits := 8 }} "
            f"= {expect} := by decide +kernel\n"]
    cache.run_lean("".join(code), 1, cache.MEMORY_MIB)


def accept(fn, cuts, post="some (some ⟨10, 10⟩)"):
    witness(fn, cuts, post, "true")


def reject(fn, cuts, post="some (some ⟨10, 10⟩)"):
    witness(fn, cuts, post, "false")


LOOP = '''define i8 @lp() {
entry:
  %i0 = add i8 0, 0
  br label %head
head:
  %i = phi i8 [ %i0, %entry ], [ %next, %head ]
  %next = add i8 %i, 1
  %c = icmp ult i8 %next, 10
  br i1 %c, label %head, label %exit
exit:
  ret i8 %next
}
'''


class NegativeReducedProduct(unittest.TestCase):
    def test_honest_loop_accepts(self):
        fn = parse(LOOP)
        accept(fn, rp.ReducedProduct(fn).encoded)

    def test_back_edge_widened_rejected(self):
        # `next = 10` never takes the loop arm, so a back-edge cut
        # admitting it is wider than the guard refinement allows.
        fn = parse(LOOP)
        cuts = rp.ReducedProduct(fn).encoded
        reject(fn, cuts.replace('("next", some ⟨1, 9⟩)',
                                '("next", some ⟨1, 10⟩)'))

    def test_exit_cut_moved_rejected(self):
        # The false arm of `next < 10` is exactly `next = 10`; widening
        # the exit cut to admit 9 leaves the `post` uncovered.
        fn = parse(LOOP)
        cuts = rp.ReducedProduct(fn).encoded
        reject(fn, cuts.replace('("next", some ⟨10, 10⟩)',
                                '("next", some ⟨9, 10⟩)'))

    def test_entry_seed_shifted_rejected(self):
        # The first visit binds `i0` to 0; seeding 1 makes the first
        # `next` land outside the back-edge cut's first visit.
        fn = parse(LOOP)
        cuts = rp.ReducedProduct(fn).encoded
        reject(fn, cuts.replace('("i0", some ⟨0, 0⟩)',
                                '("i0", some ⟨1, 1⟩)', 1))

    def test_dropped_back_edge_cut_rejected(self):
        # Without the `head -> head` cut the second visit of the loop
        # has no admission, however sound the remaining cuts are.
        fn = parse(LOOP)
        cuts = rp.ReducedProduct(fn).cuts
        del cuts[("head", "head")]
        reject(fn, rp.certificate(cuts))

    def test_post_narrowed_rejected(self):
        # The return is exactly 10; a `post` excluding it rejects, and
        # an empty span rejects as well.
        fn = parse(LOOP)
        cuts = rp.ReducedProduct(fn).encoded
        reject(fn, cuts, post="some (some ⟨10, 9⟩)")

    def test_guard_tamper_rejected_by_honest_cuts(self):
        # The search proposes a different plan for the guard `next < 9`,
        # but the honest plan's exit band is about 10.
        fn = parse(LOOP.replace("icmp ult i8 %next, 10",
                                "icmp ult i8 %next, 9"))
        reject(fn, rp.ReducedProduct(parse(LOOP)).encoded)


if __name__ == "__main__":
    unittest.main()
