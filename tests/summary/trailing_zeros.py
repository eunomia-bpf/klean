"""Replay trailing-zero bounds across a cutpoint and a returning call."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def count(width, span, *args):
    ins = dict(op="call", callee=f"llvm.cttz.i{width}", args=args)
    return rp.evaluate(ins, {"%x": span}, None, None, None, {})


def check_intervals():
    # Compute the exact hull incrementally, including zero and aligned starts.
    for width in range(1, 9):
        values = [next((i for i in range(width) if x & (1 << i)), width)
                  for x in range(1 << width)]
        for lo, first in enumerate(values):
            low = high = first
            for hi in range(lo, len(values)):
                low, high = min(low, values[hi]), max(high, values[hi])
                span, expected = rp.Span(lo, hi), rp.Span(low, high)
                assert count(width, span, "%x", "0") == expected
                assert count(width, span, "%x", "1") == (expected if lo else None)


def main():
    check_intervals()
    assert count(8, rp.Span(255, 256), "%x", "true") is None
    assert count(8, rp.WORD, "-8", "true") == rp.Span(3, 3)
    for args in ((), ("%x",), ("%x", "%x"), ("%x", "2"), ("poison", "false")):
        assert count(8, rp.Span(1, 1), *args) is None

    path = HERE / "trailing_zeros.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["alignment_count"], names["shift_by_alignment"]
    zero = names["defined_trailing_zero"]
    assert plans[dep].cuts["entry", "count"]["%offset"] == rp.Span(13, 20)
    assert posts[dep] == rp.Span(0, 4) and posts[zero] == rp.Span(0, 8)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks),
              rp.theorem(1, functions, {zero: plans[zero]}, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Narrowing loses an actual result. Widening allows a shift by eight.
    for post in (rp.Span(1, 4), rp.Span(0, 3), rp.Span(0, 5)):
        reject(functions, {**selected, dep: replace(selected[dep], post=post)})
    reject(functions, {zero: replace(plans[zero], post=rp.Span(0, 7))})

    for operand, expected in (("0", None), ("poison", None), ("32", rp.Span(5, 5))):
        changed = list(rp.extract.iter_functions(source.replace("i8 %offset,", f"i8 {operand},")))
        plan = rp.propose(changed[dep], {}, {})
        assert plan.post == expected
        reject(changed, selected)
        if expected is None:
            reject(changed, {dep: replace(plan, post=rp.WORD)})
    changed = list(rp.extract.iter_functions(source.replace("i1 false)", "i1 true)")))
    assert rp.propose(changed[zero], {}, {}).post is None
    reject(changed, {zero: replace(plans[zero], post=rp.WORD)})

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two trailing-zero tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
