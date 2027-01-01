"""Sign extension at the source sign bit, checked through summary replay.

A source span wholly below the sign bit keeps its span after `sext`.
When the source can reach the sign bit, extension may set every high
bit, so the sound promise is the full word. A forged zero-extended
promise, and a poison body, must both be rejected by Lean replay.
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

    # Positive source: [0, 3] survives sext; [0, 2] drops a real value,
    # widening the mask, and poison lose the defined result.
    replay("shift_by_positive", "positive_sign", rp.Span(0, 3), rp.Span(0, 2),
           ("and i8 %x, 3", "and i8 %x, 7"),
           ("%w = sext i8 %v to i32", "%w = sext i8 poison to i32"))
    # Negative-capable source: only WORD is sound. A forged [0, 2]
    # zero-extended promise drops the sign-extended -1, and poison loses
    # the defined result.
    replay("test_negative", "negative_sign", rp.WORD, rp.Span(0, 2),
           ("%w = sext i8 %v to i32", "%w = sext i8 poison to i32"))
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two sign-extension tables and rejected {len(chunks) - 4} invalid tables")


if __name__ == "__main__":
    main()
