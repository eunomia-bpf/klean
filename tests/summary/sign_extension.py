"""Sign-extension summaries on emitted SSA: replay and reject forged tables.

A positive range below the i8 sign bit extends to the same range in i32.
When the source can be negative, sext reaches high i32 words, so a
zero-extended 0..255 return interval is forged and must be rejected.
A poison source changes the declaration and must also be rejected.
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
        assert posts[dep] == expected, (posts[dep], expected)
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        reject(functions, {**selected, dep: replace(selected[dep], post=forged)})
        for old, new in changes:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
            reject(changed, selected)

    replay("test_positive_widen", "positive_widen", rp.Span(0, 127), rp.Span(0, 126),
           ("and i8 %x, 127", "and i8 %x, 255"),
           ("and i8 %x, 127", "and i8 poison, 127"))
    replay("test_negative_widen", "negative_widen", rp.WORD, rp.Span(0, 255),
           ("sext i8 %x to i32", "sext i8 poison to i32"))
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two sign-extension tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
