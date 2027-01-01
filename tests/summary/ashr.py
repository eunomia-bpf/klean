"""Compare arithmetic shifts with signed integers and replay SSA call tables."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def intervals(width):
    for lo in range(width):
        for hi in range(lo, width):
            yield rp.Span(lo, hi)


def check_bounds():
    # Enumerate every pair of legal operand intervals on small words.
    for width in range(1, 6):
        modulus = 1 << width
        signed = [x if x < modulus // 2 else x - modulus for x in range(modulus)]
        for values in intervals(modulus):
            for counts in intervals(width):
                results = [(x >> k) % modulus for x in signed[values.lo:values.hi + 1]
                           for k in range(counts.lo, counts.hi + 1)]
                actual = rp.binary("ashr", {}, width, values, counts)
                assert actual == rp.Span(min(results), max(results)), (width, values, counts)


def main():
    check_bounds()
    path = HERE / "ashr.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    chunks = [rp.HEADER]

    def reject(bodies, selected):
        i = len(chunks) - 1
        defs, rows = rp.table(i, bodies, selected, ranks)
        chunks.append(defs + f"theorem cert_{i} : Reduced.checkTable [{', '.join(rows)}] "
                      "= false := by decide +kernel\n")

    def replay(name, lo, hi, *mutations):
        caller, callee = names["use_" + name], names[name]
        assert posts[callee] == rp.Span(lo, hi)
        assert rp.infer(functions[caller]) is None
        selected = rp.dispatch(caller, functions, bindings, posts, plans)
        assert selected and selected[caller].dependencies == (callee,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for forged in (rp.Span(lo + 1, hi), rp.Span(lo, hi - 1)):
            reject(functions, {**selected, callee: replace(selected[callee], post=forged)})
        for old, new in mutations:
            assert source.count(old) == 1
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
            reject(changed, selected)

    replay("positive_shift", 2, 5,
           ("add i8 %bit, 2", "add i8 %bit, 7"),
           ("ashr i8 %value, %count", "ashr i8 %value, poison"),
           ("ashr i8 %value, %count", "ashr exact i8 %value, %count"))
    replay("negative_shift", 248, 253,
           ("ashr i8 %neg, %amount", "lshr i8 %neg, %amount"),
           ("ashr i8 %neg, %amount", "ashr exact i8 %neg, %amount"),
           ("ashr i8 %neg, %amount", "ashr i8 poison, %amount"),
           ("add i8 %bit, 1", "add i8 %bit, 0"))
    replay("crossing_shift", 31, 224,
           ("i1 %k, i8 1, i8 2", "i1 %k, i8 1, i8 3"),
           ("add i8 %low, 124", "add i8 %low, 120"))
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked three arithmetic shift summaries and rejected {len(chunks) - 4} tables")


if __name__ == "__main__":
    main()
