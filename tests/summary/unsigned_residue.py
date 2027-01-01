"""Unsigned i16 remainder below a variable divisor, as a returning SSA value.

Dividend [1, 15] is strictly below every divisor in [16, 31], so `urem`
returns the dividend unchanged: both endpoints survive and the result is
nonzero, so a caller may use it as a shift count and as a division
divisor. Forged endpoints and a zero-admitting divisor are rejected.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "unsigned_residue.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    root, dep = names["use_residue"], names["residue"]
    assert posts[dep] == rp.Span(1, 15), posts[dep]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, plans_):
        index = len(chunks) - 1
        defs, rows = rp.table(index, bodies, plans_, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(rows)}] "
                      "= false := by decide +kernel\n")

    # Forged endpoints claim the remainder never reaches 1 or 15.
    for forged in (rp.Span(2, 15), rp.Span(1, 14)):
        reject(functions, {**selected, dep: replace(selected[dep], post=forged)})
    # Divisor reaching 0 permits a zero remainder.
    changed = list(rp.extract.iter_functions(
        source.replace("add nuw nsw i16 %ymask, 16", "add nuw nsw i16 %ymask, 0")))
    assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
    reject(changed, selected)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print("Checked unsigned i16 residue [1,15] below divisor [16,31] and rejected 3 invalid tables")


if __name__ == "__main__":
    main()
