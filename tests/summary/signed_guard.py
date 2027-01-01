"""Check signed branch intervals and replay their use across SSA returns."""
from dataclasses import replace
import operator
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def check_intervals():
    # Enumerate the concrete preimage of each branch independently of the
    # interval calculation. Empty branches conservatively keep their input.
    for w in range(1, 5):
        sign = 1 << (w - 1)
        signed = [(x ^ sign) - sign for x in range(2 * sign)]
        for lo in range(len(signed)):
            for hi in range(lo, len(signed)):
                span = rp.Span(lo, hi)
                for k in signed:
                    for pred in ("slt", "sle", "sgt", "sge"):
                        compare = getattr(operator, pred[1:])
                        for rev in (False, True):
                            lhs, rhs = (str(k), "%n") if rev else ("%n", str(k))
                            test = dict(pred=pred, result="%c", ty=f"i{w}", lhs=lhs, rhs=rhs)
                            reg, yes, no = rp.guard_bounds(test, "%c", {"%n": span})
                            assert reg == "%n"
                            values = {True: [], False: []}
                            for x in range(lo, hi + 1):
                                taken = compare(k, signed[x]) if rev else compare(signed[x], k)
                                values[taken].append(x)
                            for branch, bound in ((True, yes), (False, no)):
                                xs = values[branch]
                                assert bound == (rp.Span(xs[0], xs[-1]) if xs else span)

    test = dict(pred="slt", result="%c", ty="i8", lhs="%n", rhs="0")
    for value in (rp.WORD, rp.Span(0, 256)):
        assert rp.guard_bounds(test, "%c", {"%n": value}) is None
    assert rp.guard_bounds(test, "%other", {"%n": rp.Span(0, 255)}) is None


def main():
    check_intervals()
    path = HERE / "signed_guard.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def accept(bodies, selected):
        chunks.append(rp.theorem(len(chunks) - 1, bodies, selected, ranks))

    def reject(bodies, selected):
        i = len(chunks) - 1
        defs, refs = rp.table(i, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(refs)}] "
                      "= false := by decide +kernel\n")

    caller, callee = names["use_negative"], names["negative_or_default"]
    assert rp.infer(functions[caller]) is None
    selected = rp.dispatch(caller, functions, bindings, posts, plans)
    assert selected and selected[caller].dependencies == (callee,)
    plan = selected[callee]
    assert plan.post == plan.cuts["entry", "keep"]["%n"] == rp.Span(128, 255)

    # Eight spellings of the same partition, including reversed operands.
    for comparison, swap in (
        ("slt i8 %n, 0", False), ("sgt i8 0, %n", False),
        ("sle i8 %n, -1", False), ("sge i8 -1, %n", False),
        ("sge i8 %n, 0", True), ("sle i8 0, %n", True),
        ("sgt i8 %n, -1", True), ("slt i8 -1, %n", True),
    ):
        variant = source.replace("slt i8 %n, 0", comparison)
        if swap:
            variant = variant.replace("label %keep, label %fallback", "label %fallback, label %keep")
        bodies = list(rp.extract.iter_functions(variant))
        assert rp.propose(bodies[callee], {}, {}) == plan
        accept(bodies, selected)

    split = names["split_signs"]
    full = rp.Span(0, 255)
    for literal, yes, no in (
        (-8, rp.Span(128, 248), full), (7, full, rp.Span(8, 127)),
        (-128, rp.Span(128, 128), full), (127, full, full),
    ):
        variant = source.replace("sle i8 %n, -8", f"sle i8 %n, {literal}")
        bodies = list(rp.extract.iter_functions(variant))
        local = rp.propose(bodies[split], {}, {})
        assert local.cuts["entry", "yes"]["%n"] == yes
        assert local.cuts["entry", "no"]["%n"] == no
        accept(bodies, {split: local})

    op = names["signed_operations"]
    ops = rp.dispatch(op, functions, bindings, posts, plans)
    assert ops[op].cuts["entry", "shift"]["%n"] == rp.Span(0, 7)
    assert ops[op].cuts["entry", "divide"]["%n"] == rp.Span(8, 127)
    accept(functions, ops)
    accepted = len(chunks) - 1

    cuts = {**plan.cuts, ("entry", "keep"): {"%n": rp.Span(129, 255)}}
    reject(functions, {**selected, callee: replace(plan, cuts=cuts)})
    for post in (rp.Span(129, 255), full):
        reject(functions, {**selected, callee: replace(plan, post=post)})
    for comparison in ("sle i8 %n, 0", "slt i8 %x, 0", "slt i8 %n, poison"):
        variant = source.replace("slt i8 %n, 0", comparison)
        reject(list(rp.extract.iter_functions(variant)), selected)
    variant = source.replace("sgt i8 8, %n", "sge i8 8, %n")
    reject(list(rp.extract.iter_functions(variant)), ops)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked {accepted} signed guard tables and rejected {len(chunks) - 1 - accepted} invalid tables")


if __name__ == "__main__":
    main()
