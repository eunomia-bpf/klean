"""Negative soundness tests for `acq_rel`/`consume` atomic orderings and
ordering-less atomic stores: the scalar replay models no ordering, so
every atomic store must stay unread and every atomic load must read the
named pointer with the ordering stripped — never a plain store of the
written value behind an address polluted by ordering text. The ordering
suffix used to name only `unordered`, `monotonic`, `acquire`, `release`
and `seq_cst`, so an `acq_rel` or `consume` store fell through and was
emitted as a plain store, and a `store atomic` with no ordering at all
was read as a plain store too. Each refusal is paired with the plain or
volatile neighbour, which still emits its real instruction. The Lean
half of the pair lives in
``tests/llvm/NegativeAtomicOrderingAcqRel.lean``."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


UNREAD_STORE = "Instr.store (Ty.i 64) Val.undef Val.undef 0"


class NegativeAtomicOrderingAcqRel(unittest.TestCase):
    def test_acq_rel_and_consume_stores_stay_unread(self):
        # Every ordering, in both syncscope spellings, must leave the
        # store unread: an 8-byte `undef` store, never the written
        # value to the named address.
        for ordering in ("acq_rel", "consume"):
            for suffix in (f" {ordering}", f' {ordering} syncscope("device")',
                           f' syncscope("device") {ordering}'):
                out = emit(f"store atomic i32 1, ptr %p{suffix}, align 4")
                self.assertIn(UNREAD_STORE, out, suffix)
                self.assertNotIn('(Val.reg "p")', out, suffix)
                self.assertNotIn('(Val.int 64 (1))', out, suffix)
                self.assertIsNone(
                    K.memory_operands(f"store atomic i32 1, ptr %p{suffix}"), suffix)
        # A register value does not read the store either.
        self.assertIn(UNREAD_STORE,
                      emit("store atomic i32 %v, ptr %p acq_rel, align 4"))

    def test_bare_atomic_store_stays_unread(self):
        # LLVM requires an ordering on an atomic store; a spelling with
        # none is still an atomic store for the scalar replay, never a
        # plain store of the written value.
        for line in ("store atomic i32 1, ptr %p",
                     "store atomic i32 1, ptr %p, align 4",
                     "store atomic volatile i32 1, ptr %p, align 4"):
            with self.subTest(line=line):
                self.assertIn(UNREAD_STORE, emit(line))
                self.assertNotIn('(Val.reg "p")', emit(line))
                self.assertIsNone(K.memory_operands(line))

    def test_acq_rel_and_consume_loads_strip_the_whole_suffix(self):
        # The ordering and the syncscope, in either order, come off the
        # address: the load reads the named pointer, not a pointer
        # named by the ordering text.
        for suffix in (" acq_rel", " consume", ' acq_rel syncscope("device")',
                       ' syncscope("device") acq_rel',
                       ' syncscope("singlethread") consume'):
            out = emit(f"%v = load atomic i32, ptr %p{suffix}, align 4")
            self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0', out, suffix)
            self.assertNotIn("syncscope", out, suffix)
        # The same strip at the operand level: no ordering token
        # survives in the returned address.
        self.assertEqual(
            K.memory_operands('load atomic i32, ptr %p acq_rel '
                              'syncscope("device")'),
            ("i32", None, "%p"))
        self.assertEqual(
            K.memory_operands('load atomic i32, ptr %p consume'),
            ("i32", None, "%p"))

    def test_plain_and_volatile_neighbours_still_emit(self):
        # The refusals above are the atomicity, not the store or load
        # shape: plain and volatile neighbours keep their operands.
        out = emit("store i32 1, ptr %p, align 4")
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.int 64 (1)) 0',
                      out)
        self.assertNotIn("Val.undef", out)
        out = emit("store volatile i32 1, ptr %p, align 4")
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.int 64 (1)) 0',
                      out)
        out = emit("%v = load i32, ptr %p, align 4")
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0', out)
        out = emit("%v = load atomic i32, ptr %p, align 4")
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0', out)


if __name__ == "__main__":
    unittest.main()
