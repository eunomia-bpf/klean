"""Replay fixed-wrap products and invalidate stale SSA return certificates."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "modular_product.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def reject(bodies, selected):
        i = len(chunks) - 1
        defs, rows = rp.table(i, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(rows)}] "
                      "= false := by decide +kernel\n")

    def replay(name, lo, hi, op, rhs, mutations):
        caller, callee = names["use_" + name], names[name]
        assert posts[callee] == rp.Span(lo, hi)
        assert rp.infer(functions[caller]) is None
        selected = rp.dispatch(caller, functions, bindings, posts, plans)
        assert selected and selected[caller].dependencies == (callee,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for forged in (rp.Span(lo + 1, hi), rp.Span(lo, hi - 1)):
            reject(functions, {**selected, callee: replace(selected[callee], post=forged)})

        original = f"{op} i8 %base, {rhs}"
        for variant in (f"{op} nuw i8 %base, {rhs}", f"{op} nsw i8 %base, {rhs}",
                        f"{op} i8 poison, {rhs}", f"{op} i8 %base, poison", *mutations):
            changed = list(rp.extract.iter_functions(source.replace(original, variant)))
            assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
            reject(changed, selected)

    # With factor 89 the endpoint residues 40 and 51 fit the stale post,
    # but the interior product 106 * 89 has residue 218.
    replay("modular_product", 8, 130, "mul", "%factor", ["mul i8 %base, 89"])
    replay("modular_shift", 64, 88, "shl", "3", ["shl i8 %base, 7", "shl i8 %base, 8"])

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two modular product summaries and rejected {len(chunks) - 3} tables")


if __name__ == "__main__":
    main()
