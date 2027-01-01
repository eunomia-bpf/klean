"""Check subtraction summaries on the emitted SSA and replay stale tables."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "subtraction.ll"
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

    def replay(caller, callee, expected, forged, *changes):
        root, dep = names[caller], names[callee]
        assert posts[dep] == expected
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        # Tighten just the callee promise, leaving the original bodies intact.
        reject(functions, {**selected, dep: replace(selected[dep], post=forged)})
        for old, new in changes:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
            reject(changed, selected)

    replay("shift_distance", "distance", rp.Span(1, 7), rp.Span(1, 6),
           ("and i8 %x, 3", "and i8 %x, 7"),
           ("sub nuw nsw i8 %high, %offset", "sub nuw nsw i8 %high, poison"))
    replay("divide_by_distance", "negative_distance", rp.Span(249, 255), rp.Span(250, 255),
           ("sub nsw i8 %offset", "sub nuw nsw i8 %offset"),
           ("and i8 %y, 3", "and i8 %y, 7"))
    # Mixed borrow admits zero and 255. Even a defined-word promise fails
    # when an unsigned borrow or a signed overflow violates a flag.
    replay("test_distance", "mixed_distance", rp.WORD, rp.Span(0, 2),
           ("sub nsw i8 %low, 1", "sub nuw i8 %low, 1"),
           ("sub nsw i8 %low, 1", "sub nsw i8 %low, -127"))
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked three subtraction tables and rejected {len(chunks) - 4} invalid tables")


if __name__ == "__main__":
    main()
