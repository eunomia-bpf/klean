"""Direct loads and stores of globals, read through the operand reader."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def emit(insn):
    fn, = K.parse_ll(f"define void @run(i32 %v) {{\nentry:\n  {insn}\n  ret void\n}}\n")
    return K.emit_insn(fn["blocks"][0][1][0])


class GlobalAccess(unittest.TestCase):
    def test_store_and_load_of_global(self):
        self.assertIn('Instr.store (Ty.i 32) (Val.glob "g") (Val.reg "v") 0',
                      emit("store i32 %v, ptr @g"))
        self.assertIn('Instr.load (Ty.i 32) (Val.glob "g") 0',
                      emit("%r = load i32, ptr @g, align 4"))

    def test_register_address_still_emits(self):
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0',
                      emit("%r = load i32, ptr %p, align 4"))

    def test_constant_expression_address_has_no_result(self):
        self.assertIn("Instr.extram", emit(
            "%r = load i32, ptr getelementptr inbounds i8, ptr @g, i64 0"))
        self.assertIn("Instr.extram", emit(
            "store i32 0, ptr getelementptr inbounds i8, ptr @g, i64 0"))


if __name__ == "__main__":
    unittest.main()
