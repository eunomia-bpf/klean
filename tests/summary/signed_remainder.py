"""Check signed remainder bounds against concrete words and returning SSA calls."""
from dataclasses import replace
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp


def check_bounds():
    for width in range(1, 5):
        sign = 1 << (width - 1)
        modulus = 2 * sign
        signed = [*range(sign), *range(-sign, 0)]
        spans = [(rp.Span(i, j), signed[i:j + 1])
                 for i in range(modulus) for j in range(i, modulus)]
        for a, xs in spans:
            for b, ys in spans:
                result = rp.binary("srem", {}, width, a, b)
                if 0 in ys or (-sign in xs and -1 in ys) or ys[0] > ys[-1]:
                    assert result is None, (width, a, b)
                    continue
                assert result is not None, (width, a, b)
                bound = result.clip(width)
                for x in xs:
                    for y in ys:
                        # Python % follows the divisor. LLVM truncates toward zero.
                        value = (x - int(x / y) * y) % modulus
                        assert bound.lo <= value <= bound.hi, (width, a, b, result, value)

    # The negative dividend interval includes a multiple of the divisor.
    # A zero and a negative residue cannot share a narrow unsigned interval.
    assert rp.binary("srem", {}, 8, rp.Span(252, 255), rp.Span(4, 4)) == rp.WORD
    assert rp.binary("srem", {}, 8, rp.Span(252, 255), rp.Span(1, 1)) == rp.Span(0, 0)


def main():
    check_bounds()
    path = HERE / "signed_remainder.ll"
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

    for name, lo, hi, divisor in (("positive_residue", 0, 7, "-9"),
                                  ("negative_residue", 252, 255, "4")):
        caller, callee = names["use_" + name], names[name]
        assert posts[callee] == rp.Span(lo, hi)
        assert rp.infer(functions[caller]) is None
        selected = rp.dispatch(caller, functions, bindings, posts, plans)
        assert selected and selected[caller].dependencies == (callee,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for forged in (rp.Span(lo + 1, hi), rp.Span(lo, hi - 1)):
            reject(functions, {**selected, callee: replace(selected[callee], post=forged)})
        for operands in ("%num, 0", "-128, -1", "poison, %den", "%num, poison", f"%num, {divisor}"):
            variant = source.replace("srem i8 %num, %den", f"srem i8 {operands}")
            changed = list(rp.extract.iter_functions(variant))
            assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
            reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two signed remainder summaries and rejected {len(chunks) - 3} tables")


if __name__ == "__main__":
    main()
