"""Replay an i16 population count across a byte boundary.

The count of 0xff00..0xffff is in [8,16]: the high byte contributes eight
required ones while the low byte contributes between zero and eight. A
caller truncates the count and divides by it, so the positive lower
bound survives. A forged upper bound of 15 loses the return 16, and
clearing the high byte moves the count to [0,8], which removes the
divisor lower bound and withholds caller credit.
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

    # The high byte is fixed at all ones; only the low byte varies.
    assert count(rp.Span(0xff00, 0xffff)) == rp.Span(8, 16)
    assert count(rp.Span(0x0100, 0x01ff)) == rp.Span(1, 9)
    assert count(rp.Span(0xffff, 0x10000)) == rp.Span(0, 16)
    assert count(rp.WORD, "65535") == rp.Span(16, 16)
    assert count(rp.WORD, "poison") is None

    path = HERE / "population_high_byte.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    dep, root = names["count_high_byte"], names["use_count"]
    assert posts[dep] == rp.Span(8, 16)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Narrowing the upper bound drops the returned word 16.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(8,15))})

    # Clear the high byte: the count becomes [0,8]. The old table no
    # longer matches the body, and a zero divisor removes caller credit.
    changed = list(rp.extract.iter_functions(source.replace("or i16 %low, -256",
                                                            "or i16 %low, 0")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    assert rp.propose(changed[dep], {}, {}).post == rp.Span(0, 8)
    reject(changed, selected)
    # With the honest zero lower bound the caller cannot divide.
    new_posts, new_plans, _ = rp.analyze(changed, bindings, graph)
    assert new_posts[dep] == rp.Span(0, 8)
    assert rp.dispatch(root, changed, bindings, new_posts, new_plans) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked an i16 population count table and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
