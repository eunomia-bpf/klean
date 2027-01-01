"""Replay an i16 unsigned remainder below a variable divisor into a caller.

The dividend spans [1, 15] and the divisor spans [16, 31], so the
remainder keeps both dividend endpoints and works as both a shift count
and a nonzero division divisor. A zero-admitting divisor, a widened
dividend and poison must each invalidate the old table.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    # The whole dividend interval lies below every divisor.
    assert rp.binary("urem", {}, 16, rp.Span(1, 15), rp.Span(16, 31)) == rp.Span(1, 15)
    # Reaching equality can produce zero and loses the lower bound.
    assert rp.binary("urem", {}, 16, rp.Span(16, 31), rp.Span(16, 31)) == rp.Span(0, 30)
    # A divisor admitting zero stays unsupported.
    assert rp.binary("urem", {}, 16, rp.Span(1, 15), rp.Span(0, 31)) is None

    path = HERE / "unsigned_residue.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    root, dep = names["use_residue"], names["below_divisor"]
    assert posts[dep] == rp.Span(1, 15), posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
    # Forged endpoints lose either the shift bound or the nonzero divisor;
    # a wider upper bound lets the shift count reach the word width.
    for forged in (rp.Span(1, 14), rp.Span(2, 15), rp.Span(1, 16)):
        reject(functions, {**selected, dep: replace(selected[dep], post=forged)})

    for old, new in [("or i16 %hmask, 16", "or i16 %hmask, 0"),
                     ("or i16 %hmask, 16", "or i16 %hmask, 8"),
                     ("and i16 %x, 15", "and i16 %x, 31"),
                     ("or i16 %lmask, 1", "xor i16 %lmask, 1"),
                     ("urem i16 %dividend, %divisor", "urem i16 poison, %divisor"),
                     ("urem i16 %dividend, %divisor", "urem i16 %dividend, poison")]:
        assert source.count(old) == 1, old
        bodies = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(bodies[dep]) != rp.declaration(functions[dep]), old
        reject(bodies, selected)

    # The zero-admitting divisor must also carry no result promise at all.
    zero_admitting = list(rp.extract.iter_functions(
        source.replace("or i16 %hmask, 16", "or i16 %hmask, 0")))
    assert rp.propose(zero_admitting[dep], {}, {}).post is None
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked the unsigned residue table and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
