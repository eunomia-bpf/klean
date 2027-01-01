"""Check the remainder lower bound at the divisor boundary.

A dividend interval [1,8] below every divisor keeps its positive lower
bound through `urem`, so a caller may use the remainder as a divisor.
When a possible divisor equals the dividend upper bound, a zero remainder
is reachable: the callee's promise becomes [0,8] and the caller's
division is no longer justified.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "remainder_boundary.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    bounded = names["bounded"]
    below, at = names["below_divisor"], names["at_divisor"]
    use_below, use_at = names["use_below"], names["use_at"]
    chunks = [rp.HEADER]

    def close(selected):
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))

    def reject(bodies, selected):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Dividend interval and both callee summaries.
    assert posts[bounded] == rp.Span(1, 8)
    assert posts[below] == rp.Span(1, 8), posts[below]
    assert posts[at] == rp.Span(0, 8), posts[at]

    # Every possible divisor is above the dividend: the caller divides by
    # the remainder and the positive lower bound survives the call.
    selected = rp.dispatch(use_below, functions, bindings, posts, plans)
    assert rp.infer(functions[use_below]) is None
    assert selected and selected[use_below].dependencies == (below,)
    assert selected[below].post == rp.Span(1, 8)
    assert selected[below].dependencies == (bounded,)
    close(selected)

    # Dropping the positive lower bound from the checked callee rejects the
    # caller table even though the callee body is unchanged.
    reject(functions, {**selected, below: replace(selected[below], post=rp.Span(0, 8))})
    reject(functions, {**selected, below: replace(selected[below], post=rp.Span(1, 7))})

    # Callee mutations that poison a divisor, widen the dividend mask, or
    # poison the dividend must invalidate the stale caller summary.
    for old, new in (("i32 9, i32 10", "i32 9, i32 poison"),
                      ("and i32 %x, 7", "and i32 %x, 15"),
                      ("and i32 %x, 7", "and i32 poison, 7")):
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert any(rp.declaration(changed[i]) != rp.declaration(functions[i])
                   for i in selected)
        reject(changed, selected)

    # At equality a zero remainder is reachable: the caller's division
    # has no summary, while the callee body itself stays closed.
    assert rp.infer(functions[use_at]) is None
    assert rp.dispatch(use_at, functions, bindings, posts, plans) is None
    selected_at = rp.dispatch(at, functions, bindings, posts, plans)
    assert selected_at
    close(selected_at)
    # A stale positive promise for the equality callee fails.
    reject(functions, {**selected_at, at: replace(selected_at[at], post=rp.Span(1, 8))})
    # The stale caller table rejects the callee whose divisor now reaches
    # the dividend upper bound.
    selected_below = rp.dispatch(use_below, functions, bindings, posts, plans)
    boundary = list(rp.extract.iter_functions(source.replace("i32 9, i32 10", "i32 8, i32 10")))
    reject(boundary, selected_below)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked remainder intervals at the divisor boundary and rejected "
          f"{len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
