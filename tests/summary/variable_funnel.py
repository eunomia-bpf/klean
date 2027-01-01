"""Replay variable funnel counts across SSA calls and challenge both range endpoints."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def check_windows():
    for op in ("fshl", "fshr"):
        # Check every count interval at a non-power-of-two width against
        # concrete shifts, including periods whose extrema are interior.
        ins = dict(op="call", callee=f"llvm.{op}.i5", args=["17", "6", "%n"])
        values = []
        for n in range(32):
            offset = 5 - n % 5 if op == "fshl" else n % 5
            values.append(((17 << 5 | 6) >> offset) & 31)
        for lo in range(32):
            for hi in range(lo, 32):
                env = {"%n": rp.Span(lo, hi)}
                got = rp.evaluate(ins, env, None, None, None, {})
                window = values[lo:hi + 1]
                assert got == rp.Span(min(window), max(window)), (op, lo, hi, got)
        # A completely unknown count still has only 64 distinct rotations.
        ins = dict(op="call", callee=f"llvm.{op}.i64", args=["1", "1", "%n"])
        assert rp.evaluate(ins, {"%n": rp.WORD}, None, None, None, {}) == rp.Span(1, 1 << 63)


def main():
    check_windows()
    path = HERE / "variable_funnel.ll"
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

    for name, lo, hi in (("left_window", 2, 5), ("right_window", 3, 7)):
        dep, root = names[name], names["use_" + name]
        assert posts[dep] == rp.Span(lo, hi)
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        # Narrowing excludes a return. Widening permits division by zero or an overshift.
        for post in (rp.Span(lo + 1, hi), rp.Span(lo, hi - 1), rp.Span(0, hi), rp.Span(lo, 8)):
            reject(functions, {**selected, dep: replace(selected[dep], post=post)})

        for old, new in (("i8 %amount)", "i8 poison)"), ("i8 %bit,", "i8 poison,")):
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            plan = rp.propose(changed[dep], {}, {})
            assert plan.post is None
            reject(changed, {dep: replace(plan, post=rp.WORD)})

    # A wider left count reaches 10, producing 8 and invalidating the shift.
    changed = list(rp.extract.iter_functions(source.replace("and i8 %x, 1", "and i8 %x, 3", 1)))
    dep = names["left_window"]
    assert rp.propose(changed[dep], {}, {}).post == rp.Span(2, 8)
    reject(changed, {dep: plans[dep]})
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two variable funnel tables and rejected {len(chunks) - 3} invalid tables")


if __name__ == "__main__":
    main()
