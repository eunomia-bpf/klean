"""Replay an i16 truncation with a shared nonzero quotient as a divisor.

The i32 interval [65545, 65560] (from a masked low part plus 65545) has
several possible low bits, but every value shares quotient 1 modulo 65536,
so truncating to i16 keeps the exact nonzero interval [9, 24]. A caller
extends that return and uses it as a udiv divisor. Adding nuw invalidates
the truncation because 65545 >= 65536, and raising the low part to 16
crosses a modulus boundary (65545 + 16 = 65561 > 65535), so the stale
certificate must be rejected in both cases.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp

WIDE = rp.Span(65545, 65560)   # i32 interval with quotient 1 mod 65536
NARROW = rp.Span(9, 24)        # exact nonzero i16 truncation


def check_transfer():
    assert rp.binary("and", {}, 32, rp.WORD, rp.Span(15, 15)) == rp.Span(0, 15)
    assert rp.binary("add", {}, 32, rp.Span(0, 15), rp.Span(65545, 65545)) == WIDE
    assert WIDE.lo // 65536 == WIDE.hi // 65536 == 1
    assert WIDE.truncate(32, 16, {}) == NARROW
    # The exact interval is nonzero, so a caller divisor is defined.
    assert NARROW.lo > 0
    assert rp.binary("udiv", {}, 32, rp.WORD, NARROW) is not None
    # Adding nuw asserts no overflow above the modulus: 65545 >= 65536.
    assert WIDE.truncate(32, 16, {"nuw": True}) is None
    # An interval straddling 131072 has no shared quotient: the exact
    # interval degrades to the full word.
    assert rp.Span(131067, 131082).truncate(32, 16, {}) == rp.Span(0, 65535)
    # A narrower mask loses interior values, and a zero lower bound
    # would allow a zero divisor.
    assert rp.Span(65545, 65552).truncate(32, 16, {}) == rp.Span(9, 16)
    assert rp.binary("udiv", {}, 32, rp.WORD, rp.Span(0, 24)) is None


def main():
    check_transfer()
    path = HERE / "truncation_i16.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["narrow_to_divisor"], names["divide_by_narrow"]
    assert posts[dep] == NARROW, posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Shrinking the interval drops a real return; a zero lower bound
    # loses the caller's nonzero divisor.
    for post in (rp.Span(NARROW.lo + 1, NARROW.hi),
                 rp.Span(NARROW.lo, NARROW.hi - 1),
                 rp.Span(0, NARROW.hi)):
        reject(functions, {**selected, dep: replace(selected[dep], post=post)})

    # Mutations that break definedness: the old summary must no longer
    # check against the changed body, even promising an arbitrary word.
    for old, new in (("trunc i32 %wide to i16", "trunc nuw i32 %wide to i16"),
                     ("trunc i32 %wide to i16", "trunc i32 poison to i16")):
        assert source.count(old) == 1, old
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        assert rp.propose(changed[dep], {}, {}).post is None
        reject(changed, selected)
        reject(changed, {dep: replace(selected[dep], post=rp.WORD)})
    # Mutations that keep a defined but different interval (a wider mask,
    # a shifted base, or a base straddling a modulus boundary): the stale
    # exact certificate must be rejected against the changed body.
    for old, new in (("and i32 %x, 15", "and i32 %x, 16"),
                     ("%wide = add i32 %low, 65545", "%wide = add i32 %low, 131067"),
                     ("%wide = add i32 %low, 65545", "%wide = add i32 %low, 65544")):
        assert source.count(old) == 1, old
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        assert rp.propose(changed[dep], {}, {}).post != NARROW
        reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked one i16 truncation table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
