"""Negative soundness tests for ordered atomic stores and loads: the
scalar replay models no ordering, so an ordered store must stay unread
(never a plain store of the written value, in either syncscope
spelling), while an ordered load is read as a plain load only after the
whole ordering suffix, syncscope included, is stripped. A bare store
and a bare load keep their operands, so the rejection is attributable
to the ordering alone. The Lean half of the pair lives in
``tests/llvm/NegativeAtomicOrdering.lean``."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeAtomicOrdering(unittest.TestCase):
    def test_ordered_stores_stay_unread(self):
        # Every ordering, in both syncscope spellings, must leave the
        # store unread: an 8-byte `undef` store, never the written
        # value to the named address.
        for ordering in ("unordered", "monotonic", "acquire", "release",
                         "seq_cst"):
            for suffix in (f" {ordering}", f' {ordering} syncscope("device")',
                           f' syncscope("device") {ordering}'):
                out = emit(f"store atomic i32 1, ptr %p{suffix}, align 4")
                self.assertIn("Instr.store (Ty.i 64) Val.undef Val.undef 0",
                              out, suffix)
                self.assertNotIn('(Val.reg "p")', out, suffix)
        # A register value and a volatile flag do not read the store
        # either.
        self.assertIn("Instr.store (Ty.i 64) Val.undef Val.undef 0",
                      emit("store atomic i32 %v, ptr %p release, align 4"))
        self.assertIn("Instr.store (Ty.i 64) Val.undef Val.undef 0",
                      emit('store atomic volatile i32 1, ptr %p release '
                           'syncscope("device"), align 4'))

    def test_plain_store_keeps_its_operands(self):
        # The untampered neighbour reads through: the rejection above
        # is the ordering, not the store shape.
        out = emit("store i32 1, ptr %p, align 4")
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.int 64 (1)) 0',
                      out)
        self.assertNotIn("Val.undef", out)

    def test_ordered_loads_strip_the_whole_suffix(self):
        # The ordering and the syncscope, in either order, come off the
        # address: the load reads the named pointer, not a pointer
        # named by the ordering text.
        for suffix in (" seq_cst", ' seq_cst syncscope("device")',
                       ' syncscope("device") acquire',
                       ' syncscope("singlethread") monotonic'):
            out = emit(f"%v = load atomic i32, ptr %p{suffix}, align 4")
            self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0', out, suffix)
            self.assertNotIn("syncscope", out, suffix)
        # The same strip at the operand level: no ordering token
        # survives in the returned address.
        self.assertEqual(
            K.memory_operands('load atomic i32, ptr %p release '
                              'syncscope("device")'),
            ("i32", None, "%p"))
        self.assertEqual(
            K.memory_operands('store atomic i32 1, ptr %p release '
                              'syncscope("device")'),
            None)
        self.assertIsNone(
            K.memory_operands("store atomic i32 1, ptr %p release"))

    def test_volatile_and_plain_loads_keep_their_operands(self):
        # Volatile alone is not an ordering: the load still reads the
        # named pointer.
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0',
                      emit("%v = load volatile i32, ptr %p, align 4"))
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0',
                      emit("%v = load i32, ptr %p, align 4"))


if __name__ == "__main__":
    unittest.main()
