"""Check left-shift flags and replay callers with signed return bounds."""
from dataclasses import replace
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp
from ashr import intervals


def check_bounds():
    for width in range(1, 6):
        modulus = 1 << width
        sign = modulus // 2
        signed = [*range(sign), *range(-sign, 0)]
        for a, b in product(intervals(modulus), intervals(width)):
            pairs = list(product(range(a.lo, a.hi + 1), range(b.lo, b.hi + 1)))
            unsigned = [x << k for x, k in pairs]
            mathematical = [signed[x] << k for x, k in pairs]
            wrapped = [x % modulus for x in unsigned]
            signed_ok = -sign <= min(mathematical) and max(mathematical) < sign
            unsigned_ok = max(unsigned) < modulus
            same_quotient = min(unsigned) // modulus == max(unsigned) // modulus
            for nsw, nuw in product((False, True), repeat=2):
                flags = dict(nsw=nsw, nuw=nuw)
                result = rp.binary("shl", flags, width, a, b)
                if (nuw and not unsigned_ok) or (nsw and not signed_ok):
                    expected = None
                elif same_quotient or signed_ok:
                    expected = rp.Span(min(wrapped), max(wrapped))
                else:
                    expected = rp.WORD
                assert result == expected, (width, flags, a, b, result, expected)


def main():
    check_bounds()
    path = HERE / "signed_shift.ll"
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

    for name, operand, hi in (("negative_left", "%base", 254), ("top_left", "-1", 255)):
        caller, callee = names["use_" + name], names[name]
        assert posts[callee] == rp.Span(128, hi)
        assert rp.infer(functions[caller]) is None
        selected = rp.dispatch(caller, functions, bindings, posts, plans)
        assert selected and selected[caller].dependencies == (callee,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for forged in (rp.Span(129, hi), rp.Span(128, hi - 1)):
            reject(functions, {**selected, callee: replace(selected[callee], post=forged)})

        # Both signed overflows would wrap inside the claimed postcondition.
        original = f"shl nsw i8 {operand}, %count"
        for change in ("shl nsw i8 64, 1", "shl nsw i8 -65, 2",
                       f"shl nuw nsw i8 {operand}, %count", f"shl nsw i8 {operand}, 8",
                       f"shl nsw i8 {operand}, poison", "shl nsw i8 poison, %count"):
            changed = list(rp.extract.iter_functions(source.replace(original, change)))
            assert rp.declaration(changed[callee]) != rp.declaration(functions[callee])
            reject(changed, selected)

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two signed shift summaries and rejected {len(chunks) - 3} tables")


if __name__ == "__main__":
    main()
