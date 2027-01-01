"""Check fixed-quotient remainders and replay callers that need nonzero results."""
from dataclasses import replace
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp
from ashr import intervals


def check_bounds():
    # Both urem and srem use this transfer on nonnegative magnitudes.
    for width in range(1, 5):
        for a, b in product(intervals(1 << width), repeat=2):
            result = rp.binary("urem", {}, width, a, b)
            if not b.lo:
                assert result is None
                continue
            pairs = product(range(a.lo, a.hi + 1), range(b.lo, b.hi + 1))
            quotients, residues = zip(*(divmod(x, y) for x, y in pairs))
            if min(quotients) == max(quotients):
                assert result == rp.Span(min(residues), max(residues)), (a, b, result)
            else:
                assert result.lo <= min(residues) and max(residues) <= result.hi, (a, b, result)


def main():
    check_bounds()
    path = HERE / "constant_quotient.ll"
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

    for op, lo, hi in (("urem", 3, 6), ("srem", 250, 253)):
        root, dep = names["use_bounded_" + op], names["bounded_" + op]
        assert posts[dep] == rp.Span(lo, hi)
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (dep,)
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for forged in (rp.Span(lo + 1, hi), rp.Span(lo, hi - 1)):
            reject(functions, {**selected, dep: replace(selected[dep], post=forged)})

        # Magnitude 24 reaches quotient 3. Magnitude 18 keeps quotient 2
        # but permits a zero residue. Neither can justify the caller.
        original = f"{op} i8 %n, %d"
        base = "add nuw i8 %a, 21" if op == "urem" else "sub nsw i8 -21, %a"
        changes = [(base, base.replace("21", n)) for n in ("23", "18")]
        changes.extend((original, f"{op} i8 {args}")
                       for args in ("%n, 0", "poison, %d", "%n, poison"))
        for old, new in changes:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            assert rp.declaration(changed[dep]) != rp.declaration(functions[dep])
            reject(changed, selected)
            fresh, proposals, _ = rp.analyze(changed, bindings, graph)
            assert rp.dispatch(root, changed, bindings, fresh, proposals) is None

    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked two constant-quotient callers and rejected {len(chunks) - 3} tables")


if __name__ == "__main__":
    main()
