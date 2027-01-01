"""Sext return promises: replay a positive range, reject a forged zero-extended one."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "sign_extension.ll"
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

    # Below the sign bit, sext preserves the [1, 8] bounds in i32.
    replay("shift_by_positive", "positive_sign_extended", rp.Span(1, 8), rp.Span(1, 7),
           ("and i8 %x, 7", "and i8 %x, 15"),
           ("add i8 %v, 1", "add i8 %v, poison"))
    # Straddling the sign bit, the honest promise is the full word;
    # Span(0, 255) would be the zero-extended range, not sign-extended.
    replay("shift_by_signed", "sign_extended", rp.WORD, rp.Span(0, 255),
           ("and i8 %x, 255", "and i8 %x, poison"),
           ("ret i32 %r", "ret i32 poison"))
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two sext tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
