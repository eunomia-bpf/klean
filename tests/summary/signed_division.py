"""Signed division and remainder range guards, checked two ways.

The untrusted search (`reduced_product.binary`) and the Lean replay
(`Reduced.rangeOK`) must agree on every example below, and `evalBinop`
pins the concrete quotients and remainders. Signed ranges are stated as
unsigned spans at width 32, as in the Lean `Span` representation.

Covered: masked -1, zero and minimum-signed dividends; zero divisors;
non-overflowing negative divisors; divisors straddling zero; exact
division (accepted only through `srem`, since a range guard cannot prove
divisibility for `sdiv`); the minimum-by-minus-one overflow; and a
divisor spanning [-2, -1]
that rejects any dividend interval including INT_MIN but accepts the
same interval with its lower endpoint raised by one.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import reduced_product as rp

W = 32
SIGN = 1 << 31
MASK = (1 << W) - 1


def u(value):
    """Unsigned word for a signed value."""
    return value % (1 << W)


def span(lo, hi):
    return rp.Span(lo, hi)


# (name, op, flags, dividend span, divisor span, accepted by the guard)
CASES = [
    # Masked -1 dividend: the unsigned span stays below the sign bit.
    ("masked -1 sdiv -1", "sdiv", {}, span(u(-1), u(-1)), span(u(-1), u(-1)), True),
    ("masked -1 srem -1", "srem", {}, span(u(-1), u(-1)), span(u(-1), u(-1)), True),
    ("masked -1 sdiv 1..2", "sdiv", {}, span(u(-1), u(-1)), span(1, 2), True),
    # Zero dividend divides by anything nonzero, including -1.
    ("zero sdiv -1", "sdiv", {}, span(0, 0), span(u(-1), u(-1)), True),
    ("zero srem -1", "srem", {}, span(0, 0), span(u(-1), u(-1)), True),
    ("zero sdiv 0", "sdiv", {}, span(0, 0), span(0, 0), False),
    ("zero srem 0", "srem", {}, span(0, 0), span(0, 0), False),
    # Minimum signed dividend: only -1 overflows.
    ("minimum sdiv -1", "sdiv", {}, span(SIGN, SIGN), span(u(-1), u(-1)), False),
    ("minimum srem -1", "srem", {}, span(SIGN, SIGN), span(u(-1), u(-1)), False),
    ("minimum sdiv -2", "sdiv", {}, span(SIGN, SIGN), span(u(-2), u(-2)), True),
    ("minimum srem -2", "srem", {}, span(SIGN, SIGN), span(u(-2), u(-2)), True),
    ("minimum sdiv 1", "sdiv", {}, span(SIGN, SIGN), span(1, 1), True),
    ("minimum sdiv 0", "sdiv", {}, span(SIGN, SIGN), span(0, 0), False),
    # Divisor spanning [-2, -1]: INT_MIN in the dividend interval traps
    # on the -1 endpoint; raising the lower endpoint by one accepts.
    ("INT_MIN..-100 sdiv -2..-1", "sdiv", {}, span(SIGN, u(-100)), span(u(-2), u(-1)), False),
    ("INT_MIN..-100 srem -2..-1", "srem", {}, span(SIGN, u(-100)), span(u(-2), u(-1)), False),
    ("INT_MIN+1..-100 sdiv -2..-1", "sdiv", {}, span(SIGN + 1, u(-100)), span(u(-2), u(-1)), True),
    ("INT_MIN+1..-100 srem -2..-1", "srem", {}, span(SIGN + 1, u(-100)), span(u(-2), u(-1)), True),
    # Non-overflowing negative divisors over a small positive dividend.
    ("small sdiv -3..-2", "sdiv", {}, span(0, 100), span(u(-3), u(-2)), True),
    ("small srem -3..-2", "srem", {}, span(0, 100), span(u(-3), u(-2)), True),
    ("small sdiv 2..3", "sdiv", {}, span(0, 100), span(2, 3), True),
    # A divisor span straddling zero may trap.
    ("straddling divisor sdiv", "sdiv", {}, span(0, 100), span(0, u(-2)), False),
    ("straddling divisor srem", "srem", {}, span(0, 100), span(0, u(-2)), False),
    # A divisor span straddling the sign bit is unbounded in signed form.
    ("sign-straddling divisor", "sdiv", {}, span(0, 100), span(SIGN - 1, SIGN), False),
    # Exact division: a range guard cannot prove divisibility for sdiv.
    ("exact sdiv 6 by 2", "sdiv", {"exact": True}, span(6, 6), span(2, 2), False),
    ("exact sdiv -6 by 2", "sdiv", {"exact": True}, span(u(-6), u(-6)), span(2, 2), False),
    ("exact srem 6 by 2", "srem", {"exact": True}, span(6, 6), span(2, 2), True),
    ("exact srem -6 by 2", "srem", {"exact": True}, span(u(-6), u(-6)), span(2, 2), True),
]


def lean_span(s):
    return f"⟨{s.lo}, {s.hi}⟩"


def main():
    chunks = [rp.HEADER]
    for i, (name, op, flags, dividend, divisor, accepted) in enumerate(CASES):
        accepted_search = rp.binary(op, flags, W, dividend, divisor) is not None
        assert accepted_search == accepted, (name, "search", accepted_search, accepted)
        flag_text = "{}"
        if flags.get("exact"):
            flag_text = "{ exact := true }"
        chunks.append(
            f"theorem cert_{i} : Reduced.rangeOK .{op} {flag_text} {W} "
            f"{lean_span(dividend)} {lean_span(divisor)} = "
            f"{str(accepted).lower()} := by decide\n")
    # Concrete quotients and remainders, including exact divisions and
    # the traps the guards above exclude.
    for j, (op, dividend, divisor, expected) in enumerate([
        ("sdiv", 6, 2, "some 3"),
        ("sdiv", u(-6), 2, f"some {u(-3)}"),
        ("sdiv", u(-6), u(-2), "some 3"),
        ("srem", 6, 2, "some 0"),
        ("srem", u(-6), 2, "some 0"),
        ("srem", 7, u(-2), "some 1"),
        ("sdiv", SIGN, u(-2), f"some {u(SIGN // 2)}"),
        ("srem", SIGN, u(-2), "some 0"),
        ("sdiv", 5, 0, "none"),
        ("srem", 5, 0, "none"),
        ("sdiv", SIGN, u(-1), "none"),
        ("srem", SIGN, u(-1), "none"),
    ]):
        chunks.append(f"theorem cert_{len(CASES) + j} : evalBinop .{op} {{}} {W} {dividend} {divisor} = "
                      f"{expected} := rfl\n")
    # An exact-flagged sdiv traps on inexact dividends.
    chunks.append(f"theorem cert_{len(CASES) + 12} : evalBinop .sdiv {{ exact := true }} 32 7 2 = none := rfl\n")
    chunks.append(f"theorem cert_{len(CASES) + 13} : evalBinop .sdiv {{ exact := true }} 32 6 2 = some 3 := rfl\n")
    rp.cache.run_lean("".join(chunks), len(CASES) + 14, rp.cache.MEMORY_MIB)
    print(f"Checked {len(CASES)} signed division/remainder guards and 14 concrete cases")


if __name__ == "__main__":
    main()
