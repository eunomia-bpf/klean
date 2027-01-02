"""Emitted allocations keep the source size and element count."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


TYPES = """
target datalayout = "e-p:64:64-i64:64"
%pair = type { i32, i64 }
"""
UNSUPPORTED = 'Instr.extram "unsupported allocation"'


def function(alloca, types=TYPES):
    text = f"{types}define void @run(i64 %n) {{\nentry:\n  %v = {alloca}\n  ret void\n}}\n"
    fn, = K.parse_ll(text)
    return fn


def emit(alloca, types=TYPES):
    return K.emit_insn(function(alloca, types)["blocks"][0][1][0])


class Alloca(unittest.TestCase):
    def test_sizes(self):
        for alloca, body in (
                ("alloca i32, align 4", "Instr.alloca (Ty.i 32) none"),
                ("alloca ptr, align 8", "Instr.alloca Ty.ptr none"),
                ("alloca [64 x i8], align 16", "Instr.alloca (Ty.arr 64 (Ty.i 8)) none"),
                ("alloca [2 x [3 x i16]]", "Instr.alloca (Ty.arr 12 (Ty.i 8)) none"),
                ("alloca %pair, align 8", "Instr.alloca (Ty.arr 16 (Ty.i 8)) none"),
                ("alloca <{ i8, i32 }>", "Instr.alloca (Ty.arr 5 (Ty.i 8)) none"),
        ):
            with self.subTest(alloca=alloca):
                self.assertIn(body, emit(alloca))

    def test_counts(self):
        for alloca, body in (
                ("alloca i32, i64 0, align 4", "Instr.alloca (Ty.i 32) (some (Val.int 64 0))"),
                ("alloca i8, i32 64", "Instr.alloca (Ty.i 8) (some (Val.int 32 64))"),
                ("alloca %pair, i64 2", "Instr.alloca (Ty.arr 16 (Ty.i 8)) (some (Val.int 64 2))"),
        ):
            with self.subTest(alloca=alloca):
                self.assertIn(body, emit(alloca))

    def test_unknown_sizes(self):
        for alloca in ("alloca i8, i64 %n", "alloca <4 x i32>", "alloca %missing",
                       "alloca i8, i32 -1", "alloca [65537 x i8]"):
            with self.subTest(alloca=alloca):
                self.assertIn(UNSUPPORTED, emit(alloca))

    def test_without_data_layout(self):
        self.assertIn("Instr.alloca (Ty.i 64) none", emit("alloca i64", types=""))
        self.assertIn(UNSUPPORTED, emit("alloca [4 x i8]", types=""))

    def test_hash_follows_the_allocation(self):
        renderings = {K.canon_fn(function(a, types)) for a, types in (
            ("alloca %pair", TYPES),
            ("alloca %pair", TYPES.replace("i32, i64", "i64, i64, i64")),
            ("alloca %pair, i64 2", TYPES),
            ("alloca i32", TYPES),
        )}
        self.assertEqual(len(renderings), 4)

    @unittest.skipUnless(shutil.which("lake"), "Lean is unavailable")
    def test_replayed_block_sizes(self):
        cases = [("alloca [64 x i8]", 64), ("alloca %pair, i64 3", 48),
                 ("alloca i32, i64 0", 0)]
        checks = "\n".join(
            f"example : (applyInstr {{ mem := Mem.empty }} (some \"v\") "
            f"({emit(alloca)} : Stmt).body).map (fun r => r.mem.blocks.map "
            f"(fun b => b.2.bytes.length)) = some [{size}] := by decide"
            for alloca, size in cases)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Alloca.lean"
            path.write_text(f"import Solver.Llvm.Semantics\nopen Klean.Llvm\n{checks}\n")
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                           cwd=ROOT, check=True)


if __name__ == "__main__":
    unittest.main()
