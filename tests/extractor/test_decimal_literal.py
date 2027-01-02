#!/usr/bin/env python3
"""Zero-padded LLVM decimal literals emit as base-ten integers."""
from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


RET = """define i64 @f() {
entry:
  ret i64 LIT
}
"""

INSERT = """define i64 @g({ i64, i1 } %a) {
entry:
  %r = insertvalue { i64, i1 } %a, i64 LIT, 0
  ret i64 %r
}
"""


def emit(module, name):
    out = StringIO()
    fn = next(K.iter_functions(module))
    K.emit_lean_fn(out, fn)
    return out.getvalue()


class DecimalLiteralTest(unittest.TestCase):
    def test_return_literal(self):
        for padded, plain in (("08", "8"), ("-08", "-8")):
            self.assertEqual(emit(RET.replace("LIT", padded), "f"),
                             emit(RET.replace("LIT", plain), "f"))
        self.assertIn("Val.int 64 (8)", emit(RET.replace("LIT", "08"), "f"))
        self.assertIn("Val.int 64 (-8)", emit(RET.replace("LIT", "-08"), "f"))

    def test_insert_literal(self):
        for padded, plain in (("08", "8"), ("-08", "-8")):
            self.assertEqual(emit(INSERT.replace("LIT", padded), "g"),
                             emit(INSERT.replace("LIT", plain), "g"))
        self.assertIn('Instr.insertvalue (Val.reg "a") (Val.int 64 (8)) 0',
                      emit(INSERT.replace("LIT", "08"), "g"))
        self.assertIn('Instr.insertvalue (Val.reg "a") (Val.int 64 (-8)) 0',
                      emit(INSERT.replace("LIT", "-08"), "g"))


if __name__ == "__main__":
    unittest.main()
