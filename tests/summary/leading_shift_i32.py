"""Exercise a 32-bit leading-zero count truncated to an eight-bit shift."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    def count(span, *args):
        ins = dict(op="call", callee="llvm.ctlz.i32", args=args)
        return rp.evaluate(ins, {"%x": span}, None, None, None, {})

    # Highest set bit 24 and, after the shift, bit 23.
    assert count(rp.Span(0x01000000, 0x01ffffff), "%x", "true") == rp.Span(7, 7)
    assert count(rp.Span(0x01000000, 0x010000ff), "%x", "1") == rp.Span(7, 7)
    assert count(rp.Span(0x00800000, 0x008000ff), "%x", "true") == rp.Span(8, 8)
    assert count(rp.Span(0, 0), "%x", "false") == rp.Span(32, 32)
    assert count(rp.Span(0, 0), "%x", "true") is None
    for args in ((), ("%x",), ("%x", "%x"), ("%x", "2"), ("poison", "true")):
        assert count(rp.Span(0x01000000, 0x01ffffff), *args) is None

    path = HERE / "leading_shift_i32.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["leading_shift_count"], names["use_leading_shift"]
    assert posts[dep] == rp.Span(7, 7), posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # A narrower promise drops the exact return; allowing shift eight is poison.
    for post in (rp.Span(6, 6), rp.Span(8, 8), rp.Span(7, 8)):
        reject(functions, {**selected, dep: replace(selected[dep], post=post)})

    # Move the fixed bit down to 23. The count becomes eight, so the shift
    # is poison and both the stale table and the new caller fail.
    assert source.count("16777216") == 1
    changed = list(rp.extract.iter_functions(source.replace("16777216", "8388608")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    assert rp.propose(changed[dep], {}, {}).post == rp.Span(8, 8)
    reject(changed, selected)
    new_posts, new_plans, _ = rp.analyze(changed, bindings, graph)
    assert new_posts[dep] == rp.Span(8, 8), new_posts[dep]
    assert rp.dispatch(root, changed, bindings, new_posts, new_plans) is None

    # A poison operand leaves the callee without any defined result.
    poisoned = list(rp.extract.iter_functions(source.replace("i32 %tag, i1", "i32 poison, i1")))
    assert rp.propose(poisoned[dep], {}, {}).post is None
    reject(poisoned, selected)
    reject(poisoned, {dep: replace(plans[dep], post=rp.WORD)})

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked one truncated leading-shift table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
