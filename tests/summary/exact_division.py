"""Replay exact division summaries and challenge them with stale callees."""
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
        spans = [rp.Span(i, j) for i in range(modulus) for j in range(i, modulus)]
        for op in ("udiv", "sdiv"):
            words = list(range(modulus)) if op == "udiv" else [*range(sign), *range(-sign, 0)]
            for a in spans:
                xs = words[a.lo:a.hi + 1]
                for b in spans:
                    ys = words[b.lo:b.hi + 1]
                    result = rp.binary(op, {"exact": True}, width, a, b)
                    # Every concrete pair must work. Discovery may conservatively
                    # skip non-unit divisor ranges and sign-crossing divisors.
                    safe = (0 not in ys and not (-sign in xs and -1 in ys)
                            and all(x % y == 0 for x in xs for y in ys))
                    if result is None:
                        assert not safe or len(ys) > 1, (op, width, a, b)
                        continue
                    assert safe, (op, width, a, b)
                    bound = result.clip(width)
                    assert all(bound.lo <= (x // y) % modulus <= bound.hi
                               for x in xs for y in ys), (op, width, a, b, bound)


def main():
    check_bounds()
    path = HERE / "exact_division.ll"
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

    def replay(caller, bounds, mutations):
        root = names[caller]
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and set(selected[root].dependencies) == {names[n] for n in bounds}
        chunks.append(rp.theorem(len(chunks) - 1, functions, selected, ranks))
        for name, (lo, hi) in bounds.items():
            i = names[name]
            assert posts[i] == rp.Span(lo, hi)
            forged = rp.Span(lo + 1, max(lo + 1, hi))
            reject(functions, {**selected, i: replace(selected[i], post=forged)})
        for original, replacements in mutations.items():
            for new in replacements:
                changed = list(rp.extract.iter_functions(source.replace(original, new)))
                assert any(rp.declaration(changed[i]) != rp.declaration(functions[i]) for i in selected)
                reject(changed, selected)

    # Inexact constants truncate into the original post, so bounds alone
    # cannot reject the changed tables. With 4 / %num, both endpoints
    # divide evenly and all quotients fit [1,4], but 4 / 3 is inexact.
    replay("use_exact_unit", {"exact_unit": (1, 4)}, {
        "udiv exact i8 %num, 1": ("udiv exact i8 7, 2", "udiv exact i8 4, %num",
                                  "udiv exact i8 %num, 0", "udiv exact i8 poison, 1")})
    replay("use_exact_negative", {"exact_negative": (252, 255)}, {
        "sdiv exact i8 %num, -1": ("sdiv exact i8 7, -2", "sdiv exact i8 -128, -1",
                                   "sdiv exact i8 %num, 0", "sdiv exact i8 %num, poison")})
    replay("use_exact_pair", {"exact_zero": (0, 0), "exact_constant": (7, 7)}, {
        "udiv exact i8 0, %den": ("udiv exact i8 1, %den", "udiv exact i8 0, %low"),
        "sdiv exact i8 -21, -3": ("sdiv exact i8 -22, -3", "sdiv exact i8 -24, -3")})
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked three exact division callers and rejected {len(chunks) - 4} tables")


if __name__ == "__main__":
    main()
