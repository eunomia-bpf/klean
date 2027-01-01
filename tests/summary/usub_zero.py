"""Unsigned saturated subtraction reaching zero in a returning SSA divisor.

`positive_difference` returns [2, 9] while the subtrahend stays in
[0, 7], so discovery keeps the selector and the caller may divide by
the result. Changing one constant to 6 makes subtraction saturate at zero:
discovery loses the selector, and the stale positive certificate is
rejected by Lean.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "usub_zero.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    root, dep = names["divide_by_positive"], names["positive_difference"]
    assert posts[dep] == rp.Span(2, 9), posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)

    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # A narrower positive promise fails at the return.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(2, 8))})
    # One changed constant makes underflow possible: the fresh analysis
    # admits zero, and the stale positive certificate is rejected.
    changed = list(rp.extract.iter_functions(source.replace("i16 9, i16 %mask", "i16 6, i16 %mask")))
    assert source.count("i16 9, i16 %mask") == 1
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    new_posts, new_plans, _ = rp.analyze(changed, bindings, graph)
    assert new_posts[dep] == rp.Span(0, 6), new_posts[dep]
    assert rp.dispatch(root, changed, bindings, new_posts, new_plans) is None
    reject(changed, selected)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked one unsigned saturation table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
