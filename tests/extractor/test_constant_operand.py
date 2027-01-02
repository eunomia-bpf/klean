#!/usr/bin/env python3
"""Operands the emitter cannot read must not replay as zero."""
from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
import extract as K
import forward

MODULE = """target triple = "x86_64-unknown-linux-gnu"
@g = external global [4 x i64]

define i64 @address(i64 %x) {
entry:
  %r = add i64 %x, ptrtoint (ptr @g to i64)
  ret i64 %r
}

define i64 @difference(i64 %x) {
entry:
  %r = xor i64 %x, sub (i64 ptrtoint (ptr @g to i64), i64 8)
  ret i64 %r
}

define i64 @undefined(i64 %x) {
entry:
  %r = add i64 %x, undef
  ret i64 %r
}
"""

CHECK = """import Solver.Llvm.Semantics
open Klean.Llvm
"""

# Each call has no result. `undef` keeps its zero replay choice.
EXPECT = """#guard (runEntryValue fn_address 2 [5]).isNone
#guard (runEntryValue fn_difference 2 [5]).isNone
-- The symbolic address is tagged, so the run above refuses it. A concrete
-- address is added; a tagged one is never truncated to its offset.
def at_ (address : Nat) : Option (Option Word) :=
  (runEntryValue fn_address 2 [5] { mem := Mem.empty, globalAddr := fun _ => address }).map
    Scalar.concrete
#guard at_ 64 == some (some 69)
#guard (at_ (2 ^ 64)).isNone
#guard (at_ (2 ^ 64 + 64)).isNone
#guard (runEntryValue fn_undefined 2 [5]).map Scalar.concrete == some (some 5)
"""


class ConstantOperandTest(unittest.TestCase):
    def test_operands(self):
        for spelling in ("ptrtoint (ptr @g to i32", "getelementptr inbounds (i8",
                         "ptrtoint (ptr addrspace(1) @g to i64", "ptrtoint (ptr @g to i64), i64 8",
                         "<i8 1, i8 2>"):
            self.assertEqual(K.lean_val(spelling), K.UNSUPPORTED, spelling)
        self.assertEqual(K.lean_val("0x10"), K.UNSIZED)
        self.assertFalse(forward.known(set(), "0x10"))
        self.assertEqual(K.lean_val("undef"), "Val.undef")
        self.assertEqual(K.lean_val("metadata !7"), "Val.undef")
        # Operand splitting may or may not keep the closing parenthesis.
        for spelling in ("ptrtoint (ptr @g to i64", "ptrtoint (ptr @g to i64)"):
            self.assertEqual(K.lean_val(spelling), '(Val.globAddr "g")')
            self.assertFalse(forward.known(set(), spelling))

    def test_replay(self):
        out = StringIO()
        for fn in K.iter_functions(MODULE):
            K.emit_lean_fn(out, fn)
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "ConstantOperand.lean"
            source.write_text(CHECK + out.getvalue().replace("List EnvSpec.Asm.Site", "List Unit")
                              + EXPECT)
            done = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                                  cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)


if __name__ == "__main__":
    unittest.main()
