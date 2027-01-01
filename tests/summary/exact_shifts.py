"""Check exact right shifts against concrete words and returning-call replay."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp
from ashr import intervals


def check_bounds():
    for width in range(1, 6):
        modulus = 1 << width
        for values in intervals(modulus):
            for counts in intervals(width + 1):  # include a count equal to the width
                pairs = [(x, k) for x in range(values.lo, values.hi + 1)
                         for k in range(counts.lo, counts.hi + 1)]
                valid = all(k < width and (x >> k) << k == x for x, k in pairs)
                for op in ("lshr", "ashr"):
                    expected = None
                    if valid:
                        results = []
                        for x, k in pairs:
                            if op == "ashr" and x >= modulus // 2:
                                x -= modulus
                            results.append((x >> k) % modulus)
                        expected = rp.Span(min(results), max(results))
                    actual = rp.binary(op, {"exact": True}, width, values, counts)
                    assert actual == expected, (op, width, values, counts, actual, expected)


def main():
    check_bounds()
    path = HERE / "exact_shifts.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    root, logical, arithmetic = (names[n] for n in ("use_shifts", "logical", "arithmetic"))
    assert posts[logical] == rp.Span(2, 4)
    assert posts[arithmetic] == rp.Span(248, 252)
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and set(selected[root].dependencies) == {logical, arithmetic}
    chunks = [rp.HEADER, rp.theorem(0, functions, selected, ranks)]

    def reject(bodies, proposals):
        i = len(chunks) - 1
        defs, rows = rp.table(i, bodies, proposals, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(rows)}] "
                      "= false := by decide +kernel\n")

    for dep, instruction, misaligned in (
            (logical, "lshr exact i8 16, %count", "lshr exact i8 12, %count"),
            (arithmetic, "ashr exact i8 -16, %count", "ashr exact i8 -14, %count")):
        lo, hi = posts[dep].lo, posts[dep].hi
        for forged in (rp.Span(lo + 1, hi), rp.Span(lo, hi - 1), rp.WORD):
            reject(functions, {**selected, dep: replace(selected[dep], post=forged)})

        # The smaller count still works for the misaligned input. Even a
        # defined-word postcondition must fail for the larger count.
        op = instruction.split()[0]
        for bad in (misaligned, f"{op} exact i8 0, 8", f"{op} exact i8 poison, 0",
                    f"{op} exact i8 0, poison", f"{op} exact i8 %count, 1"):
            changed = list(rp.extract.iter_functions(source.replace(instruction, bad)))
            plan = rp.propose(changed[dep], {}, {})
            assert plan.post is None, bad
            reject(changed, {dep: replace(plan, post=rp.WORD)})

        # No bits are lost at zero, even for a non-singleton input.
        identity = source.replace(instruction, f"{op} exact i8 %count, 0")
        changed = list(rp.extract.iter_functions(identity))
        plan = rp.propose(changed[dep], {}, {})
        assert plan.post == (rp.Span(2, 3) if dep == logical else rp.Span(1, 2))
        chunks.append(rp.theorem(len(chunks) - 1, changed, {dep: plan}, ranks))

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked three exact shift tables and rejected {len(chunks) - 4} invalid tables")


if __name__ == "__main__":
    main()
