"""Replay an i16 population count forced by a high prefix and a low OR bit.

The mask keeps the low byte's upper seven bits and the OR forces the
top bit and the low bit, so the count is in [1,9]: the interval
transfer credits one forced bit and the varying byte can add at most
eight more. The positive lower bound lets a caller divide by the
count. Dropping both forced bits moves the count to [0,8], so the
old table is stale and the caller loses its divisor lower bound.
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

    assert count(rp.Span(0x8001, 0x80fe)) == rp.Span(1, 9)
    assert count(rp.Span(0, 254)) == rp.Span(0, 8)
    assert count(rp.WORD, "65535") == rp.Span(16, 16)
    assert count(rp.WORD, "poison") is None

    path = HERE / "population_divisor.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["count_forced_bits"], names["use_count"]
    assert posts[dep] == rp.Span(1, 9)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Dropping the lower bound of one, or the upper bound of nine,
    # loses a possible count and rejects the table.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(0, 9))})
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(1, 8))})

    # Drop both forced bits: the count becomes [0,8]. The old table
    # no longer matches the body, and a zero divisor removes caller
    # credit.
    changed = list(rp.extract.iter_functions(source.replace("or i16 %low, 32769",
                                                            "or i16 %low, 0")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    assert rp.propose(changed[dep], {}, {}).post == rp.Span(0, 8)
    reject(changed, selected)
    new_posts, new_plans, _ = rp.analyze(changed, bindings, graph)
    assert new_posts[dep] == rp.Span(0, 8)
    assert rp.dispatch(root, changed, bindings, new_posts, new_plans) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked an i16 population divisor table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
