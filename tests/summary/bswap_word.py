"""Exercise i32 byte swaps with a fixed byte at either end of the input.

Each caller depends on its helper returning a nonzero divisor. Check the
exact output interval and lose caller credit when the tag can be zero.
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
    chunks = [rp.HEADER]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    cases = [
        ("swap_fixed_low", "use_swap", 1, 0xffffff01,
         "or i32 %low, 16777216", "or i32 %low, 0", 0xffffff00),
        ("swap_fixed_input_low", "use_input_low", 0x01000000, 0x01000001,
         "[ 1, %a ], [ 16777217, %b ]", "[ 0, %a ], [ 16777216, %b ]", 1),
    ]
    for helper, caller, lo, hi, old, new, cleared_hi in cases:
        dep, root = names[helper], names[caller]
        assert posts[dep] == rp.Span(lo, hi), posts[dep]
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))

        # Allowing zero loses caller safety. Narrowing drops a real result.
        for post in (rp.Span(0, hi), rp.Span(lo + 1, hi), rp.Span(lo, hi - 1)):
            reject(functions, {**selected, dep: replace(selected[dep], post=post)})

        assert source.count(old) == 1
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        reject(changed, selected)
        new_posts, new_plans, _ = rp.analyze(changed, bindings, graph)
        assert new_posts[dep] == rp.Span(0, cleared_hi), new_posts[dep]
        assert rp.dispatch(root, changed, bindings, new_posts, new_plans) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked {len(cases)} i32 byte swap tables and rejected {len(chunks) - 1 - len(cases)} invalid tables")


if __name__ == "__main__":
    main()
