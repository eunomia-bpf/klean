"""Replay narrowing bounds on extracted callers and invalidate stale tables."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "truncation.ll"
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

    def replay(callee, expected, stronger, *changes, caller=None):
        dep = names[callee]
        assert posts[dep] == expected
        if caller:
            root = names[caller]
            assert rp.infer(functions[root]) is None
            selected = rp.dispatch(root, functions, bindings, posts, plans)
            assert selected and selected[root].dependencies == (dep,)
        else:
            selected = {dep: plans[dep]}
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        reject(functions, {**selected, dep: replace(selected[dep], post=stronger)})

        for old, new in changes:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
            assert rp.propose(changed[dep], {}, {}).post is None
            # Replay the stale table, then isolate the callee. Even promising
            # an arbitrary defined word must fail on a possible poison result.
            reject(changed, selected)
            reject(changed, {dep: replace(selected[dep], post=rp.WORD)})

    replay("narrow_count", rp.Span(0, 7), rp.Span(0, 6),
           ("i16 %bounded to i8", "i16 poison to i8"),
           ("and i16 %x, 7", "and i16 %x, 255"), caller="shift_by_count")
    replay("narrow_negative", rp.Span(128, 135), rp.Span(129, 135),
           ("%low, -128", "%low, -129"),
           ("trunc nsw i16", "trunc nuw nsw i16"), caller="divide_by_negative")
    replay("narrow_unsigned", rp.Span(248, 255), rp.Span(248, 254),
           ("%low, 248", "%low, 249"),
           ("trunc nuw i16", "trunc nuw nsw i16"), caller="divide_by_unsigned")
    replay("narrow_wrapping", rp.Span(0, 255), rp.Span(1, 255),
           ("trunc i16 %wide", "trunc nuw i16 %wide"))

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked four truncation tables and rejected {len(chunks) - 5} invalid tables")


if __name__ == "__main__":
    main()
