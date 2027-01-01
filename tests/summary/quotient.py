"""Check signed quotient bounds and replay callers against changed callees."""
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def check_bounds():
    # Compare every pair of intervals on small words against concrete results.
    for width in range(1, 5):
        sign = 1 << (width - 1)
        modulus = 2 * sign
        signed = [*range(sign), *range(-sign, 0)]
        spans = [(rp.Span(i, j), signed[i:j + 1])
                 for i in range(modulus) for j in range(i, modulus)]
        for a, xs in spans:
            for b, ys in spans:
                result = rp.binary("sdiv", {}, width, a, b)
                if 0 in ys or (-sign in xs and -1 in ys):
                    assert result is None, (width, a, b)
                    continue
                if ys[0] > ys[-1]:
                    assert result is None, (width, a, b)
                    continue
                if xs[0] > xs[-1]:
                    assert result == rp.WORD, (width, a, b)
                    continue
                values = {int(Fraction(x, y)) % modulus for x in xs for y in ys}
                expected = (rp.WORD if 0 in values and modulus - 1 in values
                            else rp.Span(min(values), max(values)))
                assert result == expected, (width, a, b, result, expected)


def main():
    check_bounds()
    path = HERE / "quotient.ll"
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

    for name, lo, hi in (("same_sign", 2, 5), ("opposite_sign", 249, 252)):
        caller, callee = names["use_" + name], names[name]
        assert posts[callee] == rp.Span(lo, hi)
        assert rp.infer(functions[caller]) is None
        selected = rp.dispatch(caller, functions, bindings, posts, plans)
        assert selected and selected[caller].dependencies == (callee,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for forged in (rp.Span(lo + 1, hi), rp.Span(lo, hi - 1)):
            reject(functions, {**selected, callee: replace(selected[callee], post=forged)})
        for new in ("sdiv exact i8 %num, %den", "sdiv i8 %num, 0",
                    "sdiv i8 -128, -1", "sdiv i8 poison, %den", "sdiv i8 %num, 1"):
            variant = source.replace("sdiv i8 %num, %den", new)
            changed = list(rp.extract.iter_functions(variant))
            assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
            reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two signed quotient summaries and rejected {len(chunks) - 3} tables")


if __name__ == "__main__":
    main()
