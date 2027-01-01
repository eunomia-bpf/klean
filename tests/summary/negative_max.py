"""llvm.smax.i8 over a wholly negative interval against a negative constant.

`240 - (0..15)` spans signed -31..-16, wholly negative. `smax` with
-24 clamps it to signed -24..-16, exactly raw 232..240. A widened
table over-claims, a stale table after switching to unsigned max on
a sign-crossing operand drops the high raw values, and changing the
clamp widens the interval; all must be rejected.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "negative_max.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    root, dep = names["use_negative_max"], names["negative_max"]
    assert posts[dep] == rp.Span(232, 240), posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # A narrowed low endpoint (signed -20 instead of -24) under-claims.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(236, 240))})
    # Changing the clamp from -24 to -28 widens the interval to 228..240,
    # escaping the stale lower bound.
    changed = list(rp.extract.iter_functions(source.replace("i8 %neg, i8 -24)", "i8 %neg, i8 -28)")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    reject(changed, selected)
    # Unsigned max against a positive clamp is not the signed clamp:
    # umax keeps raw 225..240 while smax would collapse to 8.
    changed = list(rp.extract.iter_functions(source.replace(
        "llvm.smax.i8", "llvm.umax.i8").replace("i8 %neg, i8 -24)", "i8 %neg, i8 8)")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    reject(changed, selected)
    # A poison operand invalidates even the exact table.
    changed = list(rp.extract.iter_functions(source.replace("and i8 %x, 15", "and i8 poison, 15")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked one negative smax table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
