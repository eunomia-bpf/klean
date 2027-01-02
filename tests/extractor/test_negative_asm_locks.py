"""Negative soundness tests for x86 `lock` prefix decoding: a tampered
template that adds a second instruction, drops the operand, swaps in
an unmodelled mnemonic, or loses the prefix must decode to
`unknown` rather than to a locked x86 kind, while the untampered
single-instruction forms keep their kinds.

The rejections are pinned at the `asm_kind` boundary the extractor
uses for every inline-assembly site, so a decoder that accepted a
multi-instruction template as `x86LockXadd` would silently admit a
second, unmodelled instruction.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K

X86 = "x86_64-linux-gnu"


def kind(template, target=X86):
    return K.parse_one_insn(
        f'call void asm sideeffect "{template}", ""()', target)["site"]["kind"]


class NegativeAsmLocks(unittest.TestCase):
    def test_untampered_locked_forms_keep_kinds(self):
        self.assertEqual(kind("lock xaddl $0, $1"), "x86LockXadd")
        self.assertEqual(kind("lock cmpxchgq $3, $1"), "x86LockCmpxchg")
        self.assertEqual(kind("lock cmpxchg16b $1"), "x86LockCmpxchg")
        self.assertEqual(kind("lock decl $0"), "x86LockRmw")
        self.assertEqual(kind("lock; xaddl $0, $1"), "x86LockXadd")

    def test_second_instruction_is_unknown(self):
        # A trailing instruction after the locked one is not the
        # locked instruction; a decoded newline separator and a
        # semicolon separator both reject.
        for template in ("lock xaddq $0,$1; sti", "lock xaddq $0,$1;sti",
                         "lock xaddl $0, $1 ; mfence",
                         r"lock xaddq $0,$1\0Asti"):
            with self.subTest(template=template):
                self.assertEqual(kind(template), "unknown")

    def test_missing_operand_or_prefix_is_unknown(self):
        for template in ("lock", "lock xaddl", "lock cmpxchg16b",
                         "lock cmpxchg16 $0, $1", "lock cmpxchg16bb $1"):
            with self.subTest(template=template):
                self.assertEqual(kind(template), "unknown")
        # Dropping the prefix, or merging it into the mnemonic, is
        # not a locked instruction.
        self.assertEqual(kind("xaddl $0, $1"), "unknown")
        self.assertEqual(kind("unlock xaddl $0, $1"), "unknown")
        self.assertEqual(kind("lockxaddl $0, $1"), "unknown")

    def test_unmodelled_mnemonic_is_unknown(self):
        self.assertEqual(kind("lock movl $0, $1"), "unknown")
        self.assertEqual(kind("lock cmpxchg16 $0, $1"), "unknown")


if __name__ == "__main__":
    unittest.main()
