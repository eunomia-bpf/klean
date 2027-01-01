"""Replay an i16 funnel right shift by a multiple of the width.

A count of 32 reduces to 0 modulo 16, so the funnel selects the low
operand: the result is the low span [16, 23], not the high span
[256, 511]. The nonzero lower bound makes the return a caller
divisor. Forging the postcondition to the high operand, narrowing or
widening the low span, and poisoning the discarded high operand
must all be rejected.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    def shift(hi, lo, count):
        ins = dict(op="call", callee="llvm.fshr.i16", args=[hi, lo, count])
        return rp.evaluate(ins, {}, None, None, None, {})

    # A width-multiple count selects the low operand; the next count
    # selects a rotated window, and a poisoned operand is undefined.
    assert shift("256", "16", "32") == rp.Span(16, 16)
    assert shift("256", "16", "48") == rp.Span(16, 16)
    assert shift("256", "16", "1") == rp.Span(8, 8)
    assert shift("poison", "16", "32") is None
    assert shift("256", "poison", "32") is None

    path = HERE / "funnel_multiple.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["funnel_multiple"], names["use_funnel_multiple"]
    assert posts[dep] == rp.Span(16, 23), posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # The high operand's span is the forged postcondition: a count of
    # a multiple of the width never selects it. Narrowing or widening
    # the low span likewise loses a return or a divisor bound.
    for forged in (rp.Span(256, 511), rp.Span(17, 23), rp.Span(16, 22),
                   rp.Span(0, 23)):
        reject(functions, {**selected, dep: replace(selected[dep], post=forged)})

    # Poisoning the discarded high operand (or its construction) must
    # remove the summary, even though the selected operand is defined.
    for old, new in (("i16 %hi,", "i16 poison,"), ("i16 %hi_low,", "i16 poison,"),
                     ("i16 %lo,", "i16 poison,")):
        assert source.count(old) == 1, old
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        plan = rp.propose(changed[dep], {}, {})
        assert plan.post is None, old
        reject(changed, {dep: replace(plan, post=rp.WORD)})

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked one i16 funnel-multiple table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
