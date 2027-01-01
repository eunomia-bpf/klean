"""Replay signed remainder identity on 16-bit ranges across returning SSA calls.

A dividend in [-8,-1] has magnitude at most 8, strictly below every divisor
magnitude in [9,16], so the signed remainder is the dividend itself and the
full interval survives as a nonzero caller divisor. The identity does not
depend on the divisor sign. A changed divisor whose magnitude reaches 8
admits a zero remainder, and a forged lower endpoint loses a return.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp

DIVIDEND = rp.Span(65528, 65535)  # signed [-8,-1]
NEGATIVE = "select i1 %k, i16 -16, i16 -9"
DIVISOR = rp.Span(65520, 65527)   # signed [-16,-9]


def check_transfer():
    assert DIVIDEND.signed(16) == rp.Span(-8, -1)
    assert rp.binary("srem", {}, 16, DIVIDEND, DIVISOR) == DIVIDEND
    # The identity holds for a positive divisor range of the same magnitude.
    assert rp.binary("srem", {}, 16, DIVIDEND, rp.Span(9, 16)) == DIVIDEND
    # A magnitude reaching 8 divides -8 exactly, so zero enters the range.
    assert rp.binary("srem", {}, 16, DIVIDEND, rp.Span(65520, 65528)) == rp.WORD
    assert rp.binary("srem", {}, 16, DIVIDEND, rp.Span(65528, 65535)) == rp.WORD
    # Small divisors make the remainder straddle zero.
    assert rp.binary("srem", {}, 16, DIVIDEND, rp.Span(1, 2)) == rp.WORD
    assert rp.binary("srem", {}, 16, DIVIDEND, rp.Span(65520, 65535)) == rp.WORD
    # A zero divisor traps.
    assert rp.binary("srem", {}, 16, DIVIDEND, rp.Span(0, 0)) is None
    # The positive mirror keeps the positive dividend below its divisor.
    assert rp.binary("srem", {}, 16, rp.Span(1, 8), rp.Span(9, 16)) == rp.Span(1, 8)


def main():
    check_transfer()
    path = HERE / "remainder_identity_i16.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["below_magnitude"], names["use_below_magnitude"]
    assert posts[dep] == DIVIDEND, posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Narrowing drops a real return (-8 or -1); a zero lower bound loses
    # the caller's nonzero divisor.
    for post in (rp.Span(DIVIDEND.lo + 1, DIVIDEND.hi),
                 rp.Span(DIVIDEND.lo, DIVIDEND.hi - 1),
                 rp.Span(DIVIDEND.hi, DIVIDEND.hi),
                 rp.Span(0, DIVIDEND.hi)):
        reject(functions, {**selected, dep: replace(selected[dep], post=post)})

    # Mutations that break the identity or definedness: the old summary
    # must no longer check against the changed body.
    for old, new in ((NEGATIVE, "select i1 %k, i16 -16, i16 -8"),
                      (NEGATIVE, "select i1 %k, i16 -8, i16 -9"),
                      (NEGATIVE, "select i1 %k, i16 -16, i16 -1"),
                      (NEGATIVE, "select i1 %k, i16 1, i16 8"),
                      ("and i16 %x, 7", "and i16 %x, 15"),
                      ("srem i16 %num, %den", "srem i16 poison, %den"),
                      ("srem i16 %num, %den", "srem i16 %num, poison")):
        assert source.count(old) == 1, old
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        reject(changed, selected)
        plan = rp.propose(changed[dep], {}, {})
        if "poison" in new:
            # Poison defeats even a defined-word claim on the new body.
            assert plan and plan.post is None
            reject(changed, {dep: replace(plan, post=rp.WORD)})
        else:
            # A zero-capable remainder gives the caller no divisor bound.
            assert plan and plan.post == rp.WORD, (new, plan and plan.post)
            assert rp.dispatch(root, changed, bindings,
                               *rp.analyze(changed, bindings, graph)[:2]) is None
    # A zero-capable divisor is undefined: no summary at all, since the
    # zero divisor appears in a selected arm.
    changed = list(rp.extract.iter_functions(source.replace(NEGATIVE, "select i1 %k, i16 0, i16 -9")))
    plan = rp.propose(changed[dep], {}, {})
    assert plan is not None and plan.post is None
    reject(changed, selected)
    # A narrower divisor keeps the identity and the caller's divisor bound.
    for new in ("select i1 %k, i16 -16, i16 -10", "select i1 %k, i16 9, i16 16"):
        changed = list(rp.extract.iter_functions(source.replace(NEGATIVE, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        plan = rp.propose(changed[dep], {}, {})
        assert plan and plan.post == DIVIDEND, (new, plan and plan.post)
        assert rp.dispatch(root, changed, bindings,
                           *rp.analyze(changed, bindings, graph)[:2]) is not None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked an i16 remainder identity table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
