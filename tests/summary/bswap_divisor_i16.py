"""Replay an i16 byte swap that turns a fixed high byte into a nonzero divisor.

Masking the argument to its low byte leaves [0, 255], and forcing the
high byte to 0x01 makes [0x0100, 0x01ff]. Swapping the bytes moves that
bit to the low byte, so the helper returns [1, 0xff01] and its caller
may divide by the result. Clearing the fixed byte changes the value to
[0, 255], whose byte swap includes zero, so the caller loses its divisor
lower bound.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    def swap(span, value="%x"):
        ins = dict(op="call", callee="llvm.bswap.i16", args=[value])
        return rp.evaluate(ins, {"%x": span}, None, None, None, {})

    # The fixed high byte 0x01 becomes the low byte 0x01.
    assert swap(rp.Span(0x0100, 0x01ff)) == rp.Span(1, 0xff01)
    assert swap(rp.Span(0x0100, 0x017f)) == rp.Span(1, 0x7f01)
    assert swap(rp.Span(0, 0)) == rp.Span(0, 0)
    assert swap(rp.Span(0xffff, 0xffff)) == rp.Span(0xffff, 0xffff)
    # Clearing the fixed byte lets the swapped low byte be zero.
    assert swap(rp.Span(0, 255)) == rp.Span(0, 0xff00)
    assert swap(rp.WORD, "poison") is None

    path = HERE / "bswap_divisor_i16.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["swap_fixed_high"], names["use_swap"]
    assert posts[dep] == rp.Span(1, 0xff01), posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Allowing zero loses caller safety. Narrowing drops the real result 0xff01.
    for post in (rp.Span(0, 0xff01), rp.Span(2, 0xff01), rp.Span(1, 0xff00)):
        reject(functions, {**selected, dep: replace(selected[dep], post=post)})

    # Clear the fixed high byte: the swap becomes [0, 0xff00], so the
    # old table no longer matches the body and the caller loses credit.
    assert source.count("or i16 %low, 256") == 1
    changed = list(rp.extract.iter_functions(source.replace("or i16 %low, 256",
                                                            "or i16 %low, 0")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    reject(changed, selected)
    new_posts, new_plans, _ = rp.analyze(changed, bindings, graph)
    assert new_posts[dep] == rp.Span(0, 0xff00), new_posts[dep]
    assert rp.dispatch(root, changed, bindings, new_posts, new_plans) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked an i16 byte-swap divisor table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
