"""Negative soundness tests for pointer-cast widths and pointer layouts
the cast-boundary suite does not pin: a pointer cast to or from `i128`,
an `addrspace(0)` spelling on either side, or any cast on a layout
whose default pointer is not a 64-bit integral word must stay
`Instr.extram` instead of borrowing the plain-`ptr` 64-bit emission.
The untampered plain-`ptr` cast on the integral `e-p:64:64` layout
still emits, so a refusal is attributable to the width or layout, not
to a wholesale refusal of pointer casts."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(body, layout="e-p:64:64"):
    text = (f'target datalayout = "{layout}"\n'
            f"define i64 @f(ptr %p, ptr addrspace(0) %z, i32 %y, i64 %x, "
            f"i128 %w) {{\nentry:\n{body}\n  ret i64 0\n}}\n")
    fn = K.parse_ll(text)[0]
    return K.emit_insn(fn["blocks"][0][1][0])


class NegativePointerCastWidths(unittest.TestCase):
    def test_i128_sides_are_extram(self):
        # The guard admits only `i1..i64` against a 64-bit pointer, so
        # an `i128` side must not be narrowed to `i64` or `i32`.
        for body in ("  %a = ptrtoint ptr %p to i128",
                     "  %a = inttoptr i128 %w to ptr"):
            out = emit(body)
            self.assertIn('Instr.extram "other"', out, body)
            self.assertNotIn("Instr.ptrtoint", out, body)
            self.assertNotIn("Instr.zext", out, body)
            self.assertNotIn("Instr.trunc", out, body)

    def test_addrspace_zero_spelling_is_extram(self):
        # The admission matches the bare `ptr` type only; the explicit
        # `addrspace(0)` spelling is refused rather than normalized
        # into the modeled 64-bit form.
        for body in ("  %a = ptrtoint ptr addrspace(0) %z to i64",
                     "  %a = inttoptr i64 %x to ptr addrspace(0)"):
            out = emit(body)
            self.assertIn('Instr.extram "other"', out, body)
            self.assertNotIn("Instr.ptrtoint", out, body)
            self.assertNotIn("Instr.zext", out, body)

    def test_non_64bit_pointer_layouts_refuse(self):
        # A 32-bit default pointer, or a 64-bit pointer with an
        # 8-byte alignment the integral layout does not carry, has no
        # modeled 64-bit address word: even the plain `ptr` casts are
        # refused, in both directions and at `i32` too.
        for layout in ("e-p:32:32", "e-p:64:64:64:8:32"):
            for body in ("  %a = ptrtoint ptr %p to i64",
                         "  %a = ptrtoint ptr %p to i32",
                         "  %a = inttoptr i64 %x to ptr",
                         "  %a = inttoptr i32 %y to ptr"):
                out = emit(body, layout)
                self.assertIn('Instr.extram "other"', out, (layout, body))
                self.assertNotIn("Instr.ptrtoint", out, (layout, body))
                self.assertNotIn("Instr.zext", out, (layout, body))

    def test_64bit_pointer_layout_still_emits(self):
        # A multi-space layout whose default pointer is a 64-bit
        # integral word admits the same casts, so the refusals above
        # are attributable to the layout, not to the cast shape.
        layout = ("e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128"
                  "-f80:128-n8:16:32:64-S128")
        self.assertIn('Instr.ptrtoint 64 (Val.reg "p")',
                      emit("  %a = ptrtoint ptr %p to i64", layout))
        self.assertIn('Instr.zext 32 64 (Val.reg "y")',
                      emit("  %a = inttoptr i32 %y to ptr", layout))

    def test_integral_layout_admits_narrow_integer_sides(self):
        # The positive controls: `i32` and `i1` integer sides keep
        # their declared widths on the integral layout.
        self.assertIn('Instr.ptrtoint 32 (Val.reg "p")',
                      emit("  %a = ptrtoint ptr %p to i32"))
        self.assertIn('Instr.zext 32 64 (Val.reg "y")',
                      emit("  %a = inttoptr i32 %y to ptr"))
        self.assertIn('Instr.ptrtoint 1 (Val.reg "p")',
                      emit("  %a = ptrtoint ptr %p to i1"))


if __name__ == "__main__":
    unittest.main()
