"""Check result intervals on fresh SSA and replay the same tables after mutations."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "scaling.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]
    rejected = 0

    def replay(caller, callee, expected, *changes):
        nonlocal rejected
        root, child = names[caller], names[callee]
        assert posts[child] == expected
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (child,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for old, new in changes:
            assert source.count(old) == 1
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[child]) != rp.declaration(functions[child])
            i = len(chunks) - 1
            defs, rows = rp.table(i, changed, selected, ranks)
            chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(rows)}] "
                          "= false := by decide +kernel\n")
            rejected += 1

    replay("divide_scaled", "scaled_factor", rp.Span(1, 32),
           ("and i8 %x, 3", "and i8 %x, 15"),  # signed overflow
           ("mul nuw nsw i8 %p, %q", "mul nuw i8 %p, 64"),
           ("mul nuw nsw i8 %p, %q", "mul i8 %p, 64"),  # defined, may wrap to zero
           ("add nuw i8 %b, 1", "add nuw i8 %b, 0"))
    replay("use_left", "scaled_left", rp.Span(1, 4),
           ("shl nuw nsw i8 %base, %count", "shl nuw nsw i8 %base, 6"),
           ("shl nuw nsw i8 %base, %count", "shl i8 %base, 7"),
           ("%count = and i8 %y, 1", "%count = and i8 %y, 8"))
    replay("use_right", "scaled_right", rp.Span(2, 7),
           ("lshr i8 %base, %count", "lshr exact i8 %base, %count"),
           ("add nuw i8 %bit, 1", "add nuw i8 %bit, 7"),
           ("add nuw i8 %bit, 1", "add nuw i8 %bit, 0"),
           ("lshr i8 %base, %count", "lshr i8 poison, %count"))

    # Wrapping without flags remains defined, even when no interval fits.
    for op, count in (("mul", 128), ("shl", 7)):
        assert rp.binary(op, {}, 8, rp.Span(1, 2), rp.Span(count, count)) == rp.WORD
        chunks.append(f"theorem cert_{len(chunks) - 1} : Reduced.binary .{op} {{}} 8 "
                      f"⟨1, 2⟩ ⟨{count}, {count}⟩ = some none := by decide +kernel\n")

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked three scaling summaries and rejected {rejected} stale tables")


if __name__ == "__main__":
    main()
