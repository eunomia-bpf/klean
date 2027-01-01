"""Check zext nneg at the source sign bit across an SSA call.

The callee masks its i8 input to [0,127] -- just below the sign bit --
then zero-extends with nneg to i16. The caller consumes the i16 result
in a branch selector. Removing nneg must keep the extension defined
because the masked bound already excludes the sign bit, while a stale
table whose callee reaches the sign bit, a widened mask, or a poison
source must be rejected.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "zero_extension.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    root, dep = names["consume"], names["widen"]
    assert posts[dep] == rp.Span(0, 127)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        index = len(chunks) - 1
        defs, refs = rp.table(index, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    # Stale table: the callee promise drops the reachable value 127.
    reject(functions, {**selected, dep: replace(selected[dep], post=rp.Span(0, 126))})
    # Replaying the original certificate against mutated bodies must fail:
    # a widened mask reaches the sign bit, and a poison source is undefined.
    for old, new in (("and i8 %x, 127", "and i8 %x, 255"),
                     ("and i8 %x, 127", "and i8 poison, 127")):
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        reject(changed, selected)

    # Removing nneg keeps the extension defined: the masked bound (127)
    # already excludes the sign bit, so the recomputed post is unchanged
    # and the no-nneg body gets its own valid certificate.
    changed = list(rp.extract.iter_functions(source.replace("zext nneg i8 %m to i16",
                                                           "zext i8 %m to i16")))
    changed_posts, changed_plans, _ = rp.analyze(changed, bindings, graph)
    assert changed_posts[dep] == rp.Span(0, 127)
    no_nneg = rp.dispatch(root, changed, bindings, changed_posts, changed_plans)
    assert no_nneg and no_nneg[root].dependencies == (dep,)
    chunks.append(rp.theorem(len(chunks) - 1, changed, no_nneg, ranks))

    # In the second pair the caller performs the extension. Widen just
    # the promise so the callee still satisfies it on both replays.
    root, dep = names["shift_below_sign"], names["below_sign"]
    assert posts[dep] == rp.Span(0, 126)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (dep,)
    chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
    widened = {**selected, dep: replace(selected[dep], post=rp.Span(0, 128))}
    reject(functions, widened)
    plain = list(rp.extract.iter_functions(source.replace("zext nneg i8 %z to i16",
                                                         "zext i8 %z to i16")))
    assert rp.declaration(plain[root]) != rp.declaration(functions[root])
    chunks.append(rp.theorem(len(chunks) - 1, plain, selected, ranks))
    chunks.append(rp.theorem(len(chunks) - 1, plain, widened, ranks))
    for new in ("and i8 %x, 255", "and i8 poison, 126"):
        changed = list(rp.extract.iter_functions(source.replace("and i8 %x, 126", new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked five zero-extension tables and rejected {len(chunks) - 6} invalid tables")


if __name__ == "__main__":
    main()
