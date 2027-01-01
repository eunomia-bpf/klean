"""Logical right shift by zero preserves bounds; a width count does not.

The by-zero callee shifts the non-singleton span [16, 23] by a count
masked to 0, so its post is exactly that span. The caller is only
certified through the callee summary: narrowing the post, shifting by
a non-zero constant, or widening the count mask must all be rejected.
The same shift with the count raised to the operand width (8) is
unbounded, so its summary is the full word and no narrow post certifies.
"""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def main():
    path = HERE / "logical_count.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def reject(bodies, selected):
        index = len(chunks) - 1
        defs, rows = rp.table(index, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{index} : Reduced.checkTable [{', '.join(rows)}] "
                      "= false := by decide +kernel\n")

    # lshr by zero: the post is the unchanged non-singleton span.
    caller, callee = names["use_logical_by_zero"], names["logical_by_zero"]
    assert posts[callee] == rp.Span(16, 23), posts[callee]
    assert rp.infer(functions[caller]) is None
    selected = rp.dispatch(caller, functions, bindings, posts, plans)
    assert selected and selected[caller].dependencies == (callee,)
    chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
    # Reject a narrower post on either end.
    for forged in (rp.Span(17, 23), rp.Span(16, 22)):
        reject(functions, {**selected, callee: replace(selected[callee], post=forged)})
    # Reject the stale table when the count is no longer zero or the
    # operand span changes.
    for old, new in (("and i8 %k, 0", "and i8 %k, 1"),
                     ("and i8 %k, 0", "and i8 %k, 255"),
                     ("or i8 %low, 16", "or i8 %low, 32"),
                     ("lshr i8 %value, %count", "lshr i8 %value, poison")):
        changed = list(rp.extract.iter_functions(source.replace(old, new)))
        assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
        reject(changed, selected)

    # lshr by the operand width: the count is not below the width, so
    # the callee has no bounded summary and the caller cannot dispatch
    # through it. The invalid count is rejected outright.
    caller, callee = names["use_logical_by_width"], names["logical_by_width"]
    assert posts[callee] is None, posts[callee]
    assert rp.propose(functions[callee], {}, {}).post is None
    assert rp.infer(functions[caller]) is None
    assert rp.dispatch(caller, functions, bindings, posts, plans) is None
    # Raising the by-zero count to the width also invalidates the
    # certified by-zero table.
    changed = list(rp.extract.iter_functions(
        source.replace("and i8 %k, 0", "add i8 %k, 8")))
    zero_callee = names["logical_by_zero"]
    assert rp.declaration(changed[zero_callee]) != rp.declaration(functions[zero_callee])
    selected_zero = rp.dispatch(names["use_logical_by_zero"], functions, bindings, posts, plans)
    reject(changed, selected_zero)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked logical shift tables and rejected {len(chunks) - 2} invalid tables")


if __name__ == "__main__":
    main()
