"""Check signed multiplication, both overflow flags, and returning SSA replay."""
from dataclasses import replace
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def check_bounds():
    for width in range(1, 5):
        modulus = 1 << width
        sign = modulus // 2
        signed = [*range(sign), *range(-sign, 0)]
        spans = [(rp.Span(i, j), range(i, j + 1))
                 for i in range(modulus) for j in range(i, modulus)]
        for (a, xs), (b, ys) in product(spans, repeat=2):
            unsigned = [x * y for x in xs for y in ys]
            mathematical = [signed[x] * signed[y] for x in xs for y in ys]
            wrapped = [n % modulus for n in unsigned]
            for nsw, nuw in product((False, True), repeat=2):
                flags = dict(nsw=nsw, nuw=nuw)
                result = rp.binary("mul", flags, width, a, b)
                overflow = ((nuw and max(unsigned) >= modulus) or
                            (nsw and (min(mathematical) < -sign or max(mathematical) >= sign)))
                assert (result is None) == overflow, (width, flags, a, b, result)
                if not overflow:
                    bound = result.clip(width)
                    assert bound.lo <= min(wrapped) and max(wrapped) <= bound.hi, (
                        width, flags, a, b, result)
                    if min(unsigned) // modulus == max(unsigned) // modulus:
                        assert result == rp.Span(min(wrapped), max(wrapped))


def main():
    check_bounds()
    path = HERE / "signed_product.ll"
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

    for name, lo, hi, overflow in (("positive_product", 1, 32, "-16, -17"),
                                    ("negative_product", 128, 255, "-24, 16")):
        caller, callee = names["use_" + name], names[name]
        assert posts[callee] == rp.Span(lo, hi)
        assert rp.infer(functions[caller]) is None
        selected = rp.dispatch(caller, functions, bindings, posts, plans)
        assert selected and selected[caller].dependencies == (callee,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for forged in (rp.Span(lo + 1, hi), rp.Span(lo, hi - 1)):
            reject(functions, {**selected, callee: replace(selected[callee], post=forged)})

        # Both overflowing constants would wrap back inside the proposed
        # interval. Neither a wrapped value nor a safe signed product can
        # discharge a violated flag.
        for change in (f"mul nsw i8 {overflow}", "mul nuw nsw i8 %a, %b",
                       "mul nsw i8 poison, %b", "mul nsw i8 %a, poison"):
            variant = source.replace("mul nsw i8 %a, %b", change)
            changed = list(rp.extract.iter_functions(variant))
            assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
            reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two signed product summaries and rejected {len(chunks) - 3} tables")


if __name__ == "__main__":
    main()
