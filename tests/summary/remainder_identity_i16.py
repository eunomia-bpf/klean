"""Signed remainder identity for a negative dividend below a negative divisor.

Dividend [-8,-1] is strictly smaller in magnitude than divisor [-16,-9],
so `srem` returns the dividend unchanged: the full interval survives and
is nonzero as a caller division divisor. A forged lower endpoint and a
changed divisor that permits zero remainder are rejected.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "remainder_identity_i16.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    root, dep = names["divide_by_identity"], names["negative_identity"]
    # i16 signed spans are stored unsigned: [-8,-1] = [65528, 65535].
    assert posts[dep] == rp.Span(65528, 65535), posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, plans_):
        index = len(chunks) - 1
        defs, rows = rp.table(index, bodies, plans_, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(rows)}] "
                      "= false := by decide +kernel\n")

    # Forged lower endpoint claims the dividend never reaches -8.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(65529, 65535))})
    # Changed divisor reaching -1 permits a zero remainder.
    changed = list(rp.extract.iter_functions(
        source.replace("add i16 %ymask, -16", "add i16 %ymask, -8")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    reject(changed, selected)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print("Checked negative i16 remainder identity and rejected 2 invalid tables")


if __name__ == "__main__":
    main()
