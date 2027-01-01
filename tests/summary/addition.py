"""Replay modular addition across calls and check both overflow flags."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def check_bounds():
    # Compare every small interval pair with concrete modular sums. Signed
    # ranges crossing the sign bit can conservatively fail the nsw check.
    for width in range(1, 5):
        modulus = 1 << width
        sign = modulus // 2
        signed = [x if x < sign else x - modulus for x in range(modulus)]
        spans = [rp.Span(lo, hi) for hi in range(modulus) for lo in range(hi + 1)]
        for a in spans:
            for b in spans:
                pairs = [(x, y) for x in range(a.lo, a.hi + 1) for y in range(b.lo, b.hi + 1)]
                sums = [(x + y) % modulus for x, y in pairs]
                expected = rp.Span(min(sums), max(sums))
                uw = all(x + y < modulus for x, y in pairs)
                sw = all(-sign <= signed[x] + signed[y] < sign for x, y in pairs)
                for nuw, nsw in ((False, False), (True, False), (False, True), (True, True)):
                    result = rp.binary("add", dict(nuw=nuw, nsw=nsw), width, a, b)
                    if result is None:
                        assert (nuw and not uw) or (nsw and (
                            not sw or a.lo < sign <= a.hi or b.lo < sign <= b.hi))
                    else:
                        assert (not nuw or uw) and (not nsw or sw)
                        assert result.clip(width) == expected, (width, a, b, result)


def main():
    check_bounds()
    path = HERE / "addition.ll"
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

    def replay(name, hi, *changes):
        root, dep = names["use_" + name], names[name]
        assert posts[dep] == rp.Span(1, hi)
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for forged in (rp.Span(2, hi), rp.Span(1, hi - 1)):
            reject(functions, {**selected, dep: replace(selected[dep], post=forged)})
        for old, new in changes:
            assert source.count(old) == 1
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
            reject(changed, selected)

    replay("wrapped_sum", 7,
           ("add nuw i8 %low, 5", "add nuw i8 %low, 4"),
           ("add nuw i8 %low, 5", "add nuw i8 %low, 6"),
           ("add nsw i8 %negative", "add nuw nsw i8 %negative"),
           ("add nsw i8 %negative", "add nsw i8 poison"))
    replay("plain_sum", 4,
           ("add i8 -128", "add nsw i8 -128"),
           ("add i8 -128", "add nuw i8 -128"),
           ("add i8 -128, %negative", "add i8 -128, poison"))
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two addition summaries and rejected {len(chunks) - 3} tables")


if __name__ == "__main__":
    main()
