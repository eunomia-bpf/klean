#!/usr/bin/env python3
"""Zero-padded LLVM decimals longer than Python's digit limit must not abort.

LLVM accepts arbitrarily long zero-padded spellings; the extractor must
read a zero-padded aggregate index and a zero-padded tracked literal
exactly as their short controls, and refuse an out-of-domain index as
`Instr.extram` instead of raising.
"""
from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


PAD = "0" * 4400

AGGREGATE = """define i8 @f() {
entry:
  %a = insertvalue { i8, i8 } zeroinitializer, i8 42, IDX
  %b = extractvalue { i8, i8 } %a, IDX
  ret i8 %b
}
"""

TRACKED = """define i8 @g({ i8, i1 } %a) {
entry:
  %r = insertvalue { i8, i1 } %a, i8 LIT, 0
  ret i8 %r
}
"""


def emit(module):
    out = StringIO()
    fn = next(K.iter_functions(module))
    K.emit_lean_fn(out, fn)
    return out.getvalue()


class LongDecimalTest(unittest.TestCase):
    def test_zero_padded_aggregate_index(self):
        padded = emit(AGGREGATE.replace("IDX", PAD + "1"))
        plain = emit(AGGREGATE.replace("IDX", "1"))
        self.assertEqual(padded, plain)
        self.assertIn("Instr.insertvalue Val.undef Val.undef 1", padded)
        self.assertIn('Instr.extractvalue (Val.reg "a") 1', padded)
        self.assertNotIn("Instr.extram", padded)

    def test_zero_padded_tracked_literal(self):
        padded = emit(TRACKED.replace("LIT", PAD + "42"))
        plain = emit(TRACKED.replace("LIT", "42"))
        self.assertEqual(padded, plain)
        self.assertIn("Val.int 64 (42)", padded)

    def test_overlong_literal_folds_at_its_width(self):
        # `Val.int` is masked at its declared width, so the fold must
        # keep bits past 64 for an i128 literal and stay within the
        # width for a negative one.
        wide = "9" * 4301

        def folded(digits, width, sign=1):
            value = 0
            for d in digits:
                value = (value * 10 + int(d)) % (1 << width)
            return (sign * value) % (1 << width)

        self.assertEqual(K.lean_val(wide, 128),
                         f"(Val.int 128 ({folded(wide, 128)}))")
        self.assertEqual(K.lean_val("-" + wide, 64),
                         f"(Val.int 64 ({folded(wide, 64, -1)}))")
        self.assertEqual(K.lean_val("0" * 4400 + "42", 64), "(Val.int 64 (42))")

    def test_oversized_index_is_extram(self):
        # 2**32 is outside LLVM's 32-bit index domain.
        out = emit(AGGREGATE.replace("IDX", "4294967296"))
        self.assertIn("Instr.extram", out)
        self.assertNotIn("Instr.insertvalue Val.undef Val.undef 4294967296", out)


if __name__ == "__main__":
    unittest.main()
