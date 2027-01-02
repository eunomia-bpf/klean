"""Unsigned remainder at the divisor boundary, on emitted SSA.

When the dividend is strictly below every divisor, `urem` is the identity
on the dividend: the positive lower bound survives and a caller division
by the remainder is checked. At equality the remainder can be zero, so
the stale positive promise (1..7) is rejected and a caller dividing by
that remainder receives no credit.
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
    chunks = [rp.HEADER]

    def reject(bodies, selected):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    def replay(caller, callee, expected, forged, *changes):
        root, dep = names[caller], names[callee]
        assert posts[dep] == expected, (posts[dep], expected)
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        reject(functions, {**selected, dep: replace(selected[dep], post=forged)})
        for old, new in changes:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
            reject(changed, selected)

    # Dividend [1,4] below divisor [5,7]: remainder is [1,4].
    replay("divide_by_below", "below_divisor", rp.Span(1, 4), rp.Span(1, 3),
           ("add nuw nsw i8 %xmask, 1", "add nuw nsw i8 %xmask, 2"),
           ("urem i8 %dividend, %divisor", "urem i8 poison, %divisor"))
    # Dividend and divisor both [5,8]: remainder is [0,7]; the stale
    # positive promise [1,7] is rejected.
    replay("shift_by_equality", "at_equality", rp.Span(0, 7), rp.Span(1, 7),
           ("add nuw nsw i8 %xmask, 5", "add nuw nsw i8 %xmask, poison"),
           ("and i8 %y, 3", "and i8 %y, 7"))
    # Dividing by an equality remainder: the remainder may be zero, so
    # search withholds caller credit entirely (no dispatch).
    root, dep = names["divide_by_equality"], names["at_equality"]
    assert posts[dep] == rp.Span(0, 7)
    assert rp.infer(functions[root]) is None
    assert rp.dispatch(root, functions, bindings, posts, plans) is None
    reject(functions, {dep: replace(plans[dep], post=rp.Span(1, 7))})
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two remainder-boundary tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
