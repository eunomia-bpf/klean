"""Check sign-extension summaries at the source sign bit.

A positive source interval below the sign bit survives `sext` unchanged,
so the callee earns the tight return bound. Once the source interval can
reach the sign bit, sign extension may produce negative results and only
the unbounded word is sound: a zero-extended style bound must be rejected.
A poison input (an undefined phi operand) drops the source fact, so the
result is defined without a bound through `freeze`.
"""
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

    # Below the sign bit: sext preserves the [0, 31] bound; a bound that
    # drops the sign bit (mask widened to 255) or uses poison must fail.
    replay("shift_by_small_extend", "small_sign_extend", rp.Span(0, 31), rp.Span(0, 30),
           ("and i8 %x, 31", "and i8 %x, 255"),
           ("sext i8 %v to i32", "sext i8 poison to i32"))
    # Reaching the sign bit: only the unbounded word is sound, so a
    # zero-extended style [0, 255] promise is forged and must be rejected.
    replay("test_wide_extend", "wide_sign_extend", rp.WORD, rp.Span(0, 255),
           ("and i8 %x, 255", "and i8 poison, 255"))
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two sign-extension tables and rejected {len(chunks) - 4} invalid tables")


if __name__ == "__main__":
    main()
