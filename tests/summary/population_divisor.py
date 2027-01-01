"""Replay an i16 population count forced by a high prefix and a low OR bit.

The interval excludes 0x8000 and includes 0x80ff, giving counts in
[2,9]. Dropping both forced bits gives inputs in [0,254] and counts
in [0,7], so the caller loses its divisor lower bound.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    def count(span, value="%x"):
        ins = dict(op="call", callee="llvm.ctpop.i16", args=[value])
        return rp.evaluate(ins, {"%x": span}, None, None, None, {})

    assert count(rp.Span(0x8001, 0x80ff)) == rp.Span(2, 9)
    assert count(rp.Span(0, 254)) == rp.Span(0, 7)
    assert count(rp.WORD, "65535") == rp.Span(16, 16)
    assert count(rp.WORD, "poison") is None

    path = HERE / "population_divisor.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["count_forced_bits"], names["use_count"]
    assert posts[dep] == rp.Span(2, 9)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Allowing zero loses caller safety. An upper bound of eight
    # excludes the nine set bits of 0x80ff.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(0, 9))})
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(2, 8))})

    # Drop both forced bits: the count becomes [0,7]. The old table
    # no longer matches the body, and a zero divisor removes caller
    # credit.
    changed = list(rp.extract.iter_functions(source.replace("or i16 %low, 32769",
                                                            "or i16 %low, 0")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    assert rp.propose(changed[dep], {}, {}).post == rp.Span(0, 7)
    reject(changed, selected)
    new_posts, new_plans, _ = rp.analyze(changed, bindings, graph)
    assert new_posts[dep] == rp.Span(0, 7)
    assert rp.dispatch(root, changed, bindings, new_posts, new_plans) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked an i16 population divisor table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
