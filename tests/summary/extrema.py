"""Check masked unsigned extrema and replay stale return summaries."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    # Raw words 511 < 512 compare in the opposite order at width eight.
    wide = {"%x": rp.Span(510, 511), "%y": rp.Span(512, 513)}
    for op in ("umin", "umax"):
        ins = dict(op="call", callee=f"llvm.{op}.i8", args=["%x", "%y"])
        assert rp.evaluate(ins, wide, None, None, None, {}) == rp.Span(0, 255)
        for args in (["%x"], ["%x", "%y", "%x"]):
            assert rp.evaluate(dict(ins, args=args), wide, None, None, None, {}) is None

    path = HERE / "extrema.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    def mutate(dep, selected, old, new, expected):
        assert source.count(old) == 1
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
        assert rp.propose(changed[dep], {}, {}).post == expected
        reject(changed, selected)
        if expected is None:
            # Poison invalidates even a promise of an arbitrary defined word.
            reject(changed, {dep: replace(plans[dep], post=rp.WORD)})

    count, root = names["clamp_count"], names["use_clamped_count"]
    assert posts[count] == rp.Span(1, 31)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (count,)
    chunks.append(rp.theorem(0, functions, selected, ranks))
    for post in (rp.Span(2, 31), rp.Span(1, 30), rp.Span(0, 31), rp.Span(1, 32)):
        # Tighter summaries fail at the return, wider ones at the caller.
        reject(functions, {**selected, count: replace(selected[count], post=post)})
    mutate(count, selected, "i32 1, i32 %cap", "i32 0, i32 %cap", rp.Span(0, 31))
    mutate(count, selected, "i32 31", "i32 32", rp.Span(1, 32))
    mutate(count, selected, "call i32 @llvm.umin", "call i32 @llvm.smin", rp.Span(1, 2**32 - 1))
    mutate(count, selected, "i32 %x, i32 31", "i32 poison, i32 31", None)
    mutate(count, selected, "i32 1, i32 %cap", "i32 1, i32 poison", None)

    byte = names["high_byte"]
    assert posts[byte] == rp.Span(128, 255)
    single = {byte: plans[byte]}
    chunks.append(rp.theorem(len(chunks) - 1, functions, single, ranks))
    mutate(byte, single, "call i8 @llvm.umax", "call i8 @llvm.smax", rp.WORD)

    for name in ("umin_byte", "umin_byte_rev"):
        idx = names[name]
        assert posts[idx] == rp.Span(0, 128), name
        sel = {idx: plans[idx]}
        chunks.append(rp.theorem(len(chunks) - 1, functions, sel, ranks))
        # A stale bound of 127 must fail at the return.
        reject(functions, {**sel, idx: replace(sel[idx], post=rp.Span(0, 127))})
        if name == "umin_byte":
            mutate(idx, sel, "llvm.umin.i8(i8 %x, i8 128)", "llvm.umax.i8(i8 %x, i8 128)", rp.Span(128, 255))
        else:
            mutate(idx, sel, "llvm.umin.i8(i8 128, i8 %x)", "llvm.umax.i8(i8 128, i8 %x)", rp.Span(128, 255))

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two unsigned extremum tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
