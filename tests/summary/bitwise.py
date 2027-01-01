"""Check bitwise return bounds against emitted SSA and stale call tables."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "bitwise.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def reject(bodies, selected):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    def replay(caller, callee, lo, hi, *changes):
        root, dep = names[caller], names[callee]
        assert posts[dep] == rp.Span(lo, hi)
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for forged in (rp.Span(lo + 1, hi), rp.Span(lo, hi - 1)):
            reject(functions, {**selected, dep: replace(selected[dep], post=forged)})
        for old, new in changes:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
            reject(changed, selected)

    replay("divide_by_and", "and_divisor", 8, 11,
           ("add i8 %l, 12", "add i8 %l, 4"),
           ("and i8 %a, %b", "and i8 %a, poison"))
    replay("shift_by_or", "or_count", 2, 7,
           ("or i8 %l, 2", "or disjoint i8 %l, 2"),
           ("or i8 %l, 2", "or i8 %l, 0"),
           ("or i8 %l, 2", "or i8 %l, 8"))
    replay("shift_by_xor", "xor_count", 4, 7,
           ("add i8 %r, 10", "add i8 %r, 2"),
           ("add i8 %r, 10", "add i8 %r, 12"),
           ("xor i8 %a, %b", "xor i8 poison, %b"))
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked three bitwise tables and rejected {len(chunks) - 4} invalid tables")


if __name__ == "__main__":
    main()
