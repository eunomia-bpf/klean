"""zext nneg at the source sign bit across SSA calls.

A callee masks its i8 input to [0, 127], just below the sign bit, and a
caller extends the result to i16 with `zext nneg` and consumes it. The
valid table replays; a stale table (replayed against a callee that can
reach the sign bit) and a poisoned callee return are rejected.
"""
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
    assert posts[names["below_sign"]] == rp.Span(0, 127)
    assert posts[names["use_below"]] == rp.Span(1, 2)
    assert posts[names["use_plain"]] == rp.Span(1, 2)

    chunks = [rp.HEADER]
    valid = 0
    rejected = 0

    def replay(root_name, mutations=()):
        nonlocal valid, rejected
        root = names[root_name]
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (names["below_sign"],)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        valid += 1
        for old, new in mutations:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            j = len(chunks) - 1
            defs, refs = rp.table(j, changed, selected, ranks)
            assert any(rp.declaration(functions[i]) != rp.declaration(changed[i])
                       for i in selected)
            chunks.append(defs + f"theorem cert_{j} : Reduced.checkTable "
                          f"[{', '.join(refs)}] = false := by decide +kernel\n")
            rejected += 1

    replay("use_below")
    # Stale: the callee can now reach the sign bit, so the old nneg
    # certificate no longer replays.
    replay("use_below", (("and i8 %x, 127", "and i8 %x, 255"),))
    # Poison source: a poisoned callee return makes the caller uninferable
    # and the old table invalid.
    poison = list(rp.extract.iter_functions(
        source.replace("ret i8 %k", "ret i8 poison")))
    callee = next(f for f in poison if f["name"] == "below_sign")
    assert rp.propose(callee, {}, {}).post is None
    replay("use_below", (("ret i8 %k", "ret i8 poison"),))

    # Removing nneg keeps the extension defined for the masked source.
    plain = list(rp.extract.iter_functions(
        source.replace("zext nneg i8 %r to i16", "zext i8 %r to i16")))
    caller = next(f for f in plain if f["name"] == "use_below")
    assert rp.infer(caller, {"below_sign": rp.Span(0, 127)}) is not None
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked {valid} valid zext nneg tables and rejected {rejected} stale/poison tables")


if __name__ == "__main__":
    main()
