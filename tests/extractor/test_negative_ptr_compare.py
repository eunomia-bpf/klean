"""Negative soundness tests for pointer `icmp` emission the main suites
do not pin: only register, `null`/`undef`/`poison`, global, `blockaddress`
placeholder and `inttoptr` constants are pointer operands, `inttoptr`
values are read modulo the source integer width (so a wider source
cannot smuggle high bits into the 64-bit pointer), and a comparison
whose address space is not an integral 64-bit space degrades to
`extram` instead of an `IcmpType.ptr` comparison the packed model
would read as flat. Each rejection is paired with the untampered
emission it was derived from."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(body, layout="e-p:64:64"):
    text = (f'target datalayout = "{layout}"\n'
            f"define i64 @f(ptr %p, ptr %q, i32 %x) {{\nentry:\n{body}\n  ret i64 0\n}}\n")
    fn = K.parse_ll(text)[0]
    return K.emit_insn(fn["blocks"][0][1][0])


def emit_one(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativePtrCompareOperands(unittest.TestCase):
    def test_register_null_and_global_operands_keep_kind(self):
        # The untampered forms keep each operand's kind: registers stay
        # registers, `null` stays `Val.null`, a global stays `Val.glob`.
        self.assertIn("Instr.icmp (IcmpPred.eq) IcmpType.ptr (Val.reg \"p\") (Val.reg \"q\")",
                      emit("  %c = icmp eq ptr %p, %q"))
        self.assertIn("Instr.icmp (IcmpPred.ne) IcmpType.ptr (Val.reg \"p\") Val.null",
                      emit("  %c = icmp ne ptr %p, null"))
        self.assertIn("Instr.icmp (IcmpPred.eq) IcmpType.ptr (Val.glob \"g\") (Val.reg \"p\")",
                      emit("  %c = icmp eq ptr @g, %p"))

    def test_undef_and_poison_stay_distinct(self):
        # `undef` (the zero witness) and `poison` (deferral) are not
        # collapsed into a constant, so the Lean `icmp` keeps them apart.
        self.assertIn("Instr.icmp (IcmpPred.eq) IcmpType.ptr Val.undef Val.null",
                      emit("  %c = icmp eq ptr undef, null"))
        self.assertIn("Instr.icmp (IcmpPred.eq) IcmpType.ptr Val.poison Val.null",
                      emit("  %c = icmp eq ptr poison, null"))
        self.assertIn("Instr.icmp (IcmpPred.eq) IcmpType.ptr (Val.reg \"p\") Val.poison",
                      emit("  %c = icmp eq ptr %p, poison"))

    def test_non_operand_forms_are_extram(self):
        # A `gep` or `bitcast` operand has no flat word to compare: the
        # emission must not guess one from the underlying register.
        for line in (
                "%c = icmp ult ptr %p, gep i32, ptr %p, i64 1",
                "%c = icmp ult ptr %p, bitcast (i32* %p to ptr)",
                "%c = icmp ult ptr %p, load ptr, ptr %p",
        ):
            out = emit_one(line)
            self.assertNotIn("Instr.icmp", out, line)
            self.assertIn('Instr.extram', out, line)

    def test_register_inttoptr_is_extram(self):
        # A register `inttoptr` has no constant to mask, so the
        # comparison degrades instead of reading the register as a
        # pointer word of unknown provenance.
        out = emit("  %c = icmp eq ptr %p, inttoptr (i32 %x to ptr)")
        self.assertIn('Instr.extram "unsupported comparison"', out)
        self.assertNotIn("Instr.icmp", out)


class NegativePtrCompareInttoptr(unittest.TestCase):
    def test_constant_is_masked_to_source_width(self):
        # The constant is read modulo the *source* integer width, then
        # written as a 64-bit word: `-1` in i32 is 2^32-1, not 2^64-1,
        # and a value at or above 2^32 in i32 wraps to its low bits.
        self.assertIn("(Val.int 64 (4294967295))",
                      emit("  %c = icmp ult ptr %p, inttoptr (i32 -1 to ptr)"))
        self.assertIn("(Val.int 64 (18446744073709551615))",
                      emit("  %c = icmp ult ptr %p, inttoptr (i64 -1 to ptr)"))
        self.assertIn("(Val.int 64 (0))",
                      emit("  %c = icmp ult ptr %p, inttoptr (i32 4294967296 to ptr)"))
        self.assertIn("(Val.int 64 (1))",
                      emit("  %c = icmp ult ptr %p, inttoptr (i32 4294967297 to ptr)"))
        # A source wider than 64 bits is masked to 64, not kept whole.
        self.assertIn("(Val.int 64 (0))",
                      emit("  %c = icmp ult ptr %p, inttoptr (i128 18446744073709551616 to ptr)"))
        self.assertIn("(Val.int 64 (1))",
                      emit("  %c = icmp ult ptr %p, inttoptr (i128 18446744073709551617 to ptr)"))
        # The untampered in-range constant keeps its value.
        self.assertIn("(Val.int 64 (16))",
                      emit("  %c = icmp ult ptr %p, inttoptr (i64 16 to ptr)"))


class NegativePtrCompareLayout(unittest.TestCase):
    def test_non_integral_space_is_extram(self):
        # A `ni` address space has no integral word model: the same
        # comparison that emits on the integral layout degrades here,
        # while an unrelated space stays modeled.
        out = emit("  %c = icmp eq ptr %p, %p", "e-p:64:64-ni:0")
        self.assertIn('Instr.extram "unsupported comparison"', out)
        self.assertNotIn("Instr.icmp", out)
        self.assertIn("Instr.icmp (IcmpPred.eq) IcmpType.ptr",
                      emit("  %c = icmp eq ptr addrspace(1) %p, %p", "e-p:64:64-ni:0"))
        out = emit("  %c = icmp eq ptr addrspace(1) %p, %p", "e-p:64:64-ni:1")
        self.assertIn('Instr.extram "unsupported comparison"', out)

    def test_narrow_pointer_space_is_extram(self):
        # A 32-bit pointer space has no 64-bit packed word.
        out = emit("  %c = icmp eq ptr %p, %p", "e-p:32:32")
        self.assertIn('Instr.extram "unsupported comparison"', out)
        self.assertNotIn("Instr.icmp", out)

    def test_mismatched_addrspace_inttoptr_is_extram(self):
        # An `inttoptr` naming a different address space than the
        # comparison type is not a pointer of the compared kind.
        out = emit("  %c = icmp ult ptr %p, inttoptr (i64 1 to ptr addrspace(1))")
        self.assertIn('Instr.extram "unsupported comparison"', out)
        self.assertNotIn("Instr.icmp", out)
        # The same-space constant is modeled on the integral layout.
        self.assertIn("Instr.icmp (IcmpPred.ult) IcmpType.ptr",
                      emit("  %c = icmp ult ptr addrspace(1) %p, "
                           "inttoptr (i32 1 to ptr addrspace(1))"))

    def test_samesign_ptr_stays_extram(self):
        # `samesign` on pointers has no sign bit in the packed model,
        # on either layout.
        out = emit_one("%c = icmp samesign ult ptr %p, %q")
        self.assertIn('Instr.extram "unsupported comparison"', out)
        self.assertNotIn("icmpSameSign", out)


if __name__ == "__main__":
    unittest.main()
