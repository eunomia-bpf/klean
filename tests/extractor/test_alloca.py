#!/usr/bin/env python3
"""`alloca` must emit the allocation the source asks for.

The element stride comes from the module data layout and the constant
count is kept, so `alloca i32, i64 0` and `alloca i8, i64 64` do not
allocate one element, and `alloca [64 x i8]` is 64 bytes, not a pointer.
An alloca whose type cannot be sized or whose count is not constant
gives no usable pointer.
"""
from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K

DATASET = """
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
"""

STRUCT = "%struct.rec = type { i64, i32 }\n"


def allocas(module):
    return [ins for fn in K.iter_functions(module) for _, insns in fn["blocks"]
            for ins in insns if ins.get("op") == "alloca"]


def fn_with(text):
    return DATASET + STRUCT + "define void @f(i32 %n) {\nentry:\n" + text + "  ret void\n}\n"


def emitted(text):
    return [K.emit_insn(ins) for ins in allocas(fn_with(text))]


class AllocaEmission(unittest.TestCase):
    def test_constant_count_and_stride(self):
        self.assertEqual(emitted("  %a = alloca i32, i64 0\n")[0],
                         '{ result := some "a", body := '
                         'Instr.alloca (Ty.arr 4 (Ty.i 8)) (some (Val.int 64 0)) }')
        self.assertEqual(emitted("  %b = alloca i8, i64 64\n")[0],
                         '{ result := some "b", body := '
                         'Instr.alloca (Ty.arr 1 (Ty.i 8)) (some (Val.int 64 64)) }')

    def test_array_and_struct_elements(self):
        self.assertEqual(emitted("  %c = alloca [64 x i8]\n")[0],
                         '{ result := some "c", body := '
                         'Instr.alloca (Ty.arr 64 (Ty.i 8)) (some (Val.int 64 1)) }')
        self.assertEqual(emitted("  %d = alloca %struct.rec, i64 2\n")[0],
                         '{ result := some "d", body := '
                         'Instr.alloca (Ty.arr 16 (Ty.i 8)) (some (Val.int 64 2)) }')

    def test_unresolved_gives_no_pointer(self):
        for text in ("  %e = alloca i8, i64 %n\n",
                     "  %e = alloca %struct.missing\n"):
            self.assertEqual(emitted(text)[0],
                             '{ result := some "e", body := '
                             'Instr.extram "other" 0 Val.undef Val.undef }')
        # No data layout at all: nothing can be sized.
        ins = allocas("define void @f() {\nentry:\n  %p = alloca i32\n  ret void\n}\n")
        self.assertEqual(K.emit_insn(ins[0]),
                         '{ result := some "p", body := '
                         'Instr.extram "other" 0 Val.undef Val.undef }')

    def test_canon_separates_type_and_count(self):
        def canon(text):
            return K.canon_fn(K.iter_functions(fn_with(text)).__next__())
        self.assertNotEqual(canon("  %p = alloca i32, i64 0\n"),
                            canon("  %p = alloca i8, i64 64\n"))
        self.assertNotEqual(canon("  %p = alloca i8, i64 1\n"),
                            canon("  %p = alloca i8, i64 64\n"))
        self.assertNotEqual(canon("  %p = alloca [64 x i8]\n"),
                            canon("  %p = alloca i8, i64 64\n"))
        self.assertEqual(canon("  %p = alloca i8, i64 64\n"),
                         canon("  %q = alloca i8, i64 64\n"))


MODULE = DATASET + STRUCT + """
define i64 @read(i64 %n) {
entry:
  %p = alloca [8 x i64], i64 3
  %q = getelementptr inbounds [8 x i64], ptr %p, i64 %n
  %v = load i64, ptr %q
  ret i64 %v
}

define i64 @zero() {
entry:
  %p = alloca i64, i64 0
  ret i64 7
}
"""

# Fresh allocations start uninitialised, so a load from a sized
# allocation has no result; a zero-count allocation still returns.
EXPECT = """
#guard (runEntryValue fn_read 8 [0]).isNone
#guard (runEntryValue fn_zero 8 []).isSome
"""


class AllocaReplay(unittest.TestCase):
    def test_replay(self):
        out = StringIO()
        for fn in K.iter_functions(MODULE):
            K.emit_lean_fn(out, fn)
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "Alloca.lean"
            source.write_text(
                "import Solver.Llvm.Semantics\nopen Klean.Llvm\n"
                + out.getvalue().replace("List EnvSpec.Asm.Site", "List Unit")
                + EXPECT)
            done = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                                  cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)


if __name__ == "__main__":
    unittest.main()
