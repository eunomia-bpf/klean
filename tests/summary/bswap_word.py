"""Exercise an i32 byte swap of a value with a fixed high byte.

The swapped value always has 0x01 in its low byte, so the result lies in
[1, 0xffffff01] and is a nonzero divisor for the caller. A zero-inclusive
bound at the caller loses the positive lower bound, and clearing the fixed
high byte lets the result reach zero, removing caller credit.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    def swap(span, value="%x"):
        ins = dict(op="call", callee="llvm.bswap.i32", args=[value])
        return rp.evaluate(ins, {"%x": span}, None, None, None, {})

    # The top byte is fixed at 0x01, so the swapped low byte is 0x01.
    assert swap(rp.Span(0x01000000, 0x01ffffff)) == rp.Span(1, 0xffffff01)
    assert swap(rp.Span(0x02000000, 0x02ffffff)) == rp.Span(2, 0xffffff02)
    assert swap(rp.Span(0x01000000, 0x010000ff)) == rp.Span(1, 0xff000001)
    assert swap(rp.Span(0x01000000, 0x01000000)) == rp.Span(1, 1)
    assert swap(rp.WORD, "poison") is None

    path = HERE / "bswap_word.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["swap_fixed_low"], names["use_swap"]
    assert posts[dep] == rp.Span(1, 0xffffff01)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # A zero-inclusive bound at the caller no longer proves a nonzero divisor.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(0, 0xffffff01))})
    # Narrowing drops results that the swap reaches.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(2, 0xffffff01))})
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(1, 0xffffff00))})

    # Clear the fixed high byte: the swapped value can now be zero.
    changed = list(rp.extract.iter_functions(source.replace("or i32 %low, 16777216",
                                                           "or i32 %low, 0")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    assert rp.propose(changed[dep], {}, {}).post == rp.Span(0, 0xffffff00)
    reject(changed, selected)
    new_posts, new_plans, _ = rp.analyze(changed, bindings, graph)
    assert new_posts[dep] == rp.Span(0, 0xffffff00)
    assert rp.dispatch(root, changed, bindings, new_posts, new_plans) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked an i32 byte swap table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
