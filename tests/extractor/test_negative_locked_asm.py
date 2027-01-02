"""Negative soundness tests for `lock`-prefixed x86 inline assembly:
`asm_kind` classifies a template as a locked RMW, xadd or cmpxchg only
when the `lock` prefix and a listed mnemonic with a valid width suffix
survive intact. Dropping the lock, swapping in an unlisted mnemonic, a
doubled width suffix, a second instruction, or a non-x86 target must
all fall back to `unknown`, never to a locked kind. Each rejection is
paired with the untampered template."""

import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K

X86 = "x86_64-linux-gnu"
ARM = "aarch64-linux-gnu"


def kind(template, target=X86):
    return K.parse_one_insn(
        f'call void asm sideeffect "{template}", ""()', target)["site"]["kind"]


class NegativeLockedAsm(unittest.TestCase):
    def test_locked_forms_classify(self):
        for template, expected in [
            ("lock cmpxchgq $3, $1", "x86LockCmpxchg"),
            ("lock cmpxchg $1", "x86LockCmpxchg"),
            ("lock cmpxchgb $1", "x86LockCmpxchg"),
            ("lock cmpxchgw $1", "x86LockCmpxchg"),
            ("lock cmpxchg8b $1", "x86LockCmpxchg"),
            ("lock cmpxchg16b $1", "x86LockCmpxchg"),
            ("lock xadd $0, $1", "x86LockXadd"),
            ("lock xaddq $0, $1", "x86LockXadd"),
            ("lock incq $0", "x86LockRmw"),
            ("lock dec $0", "x86LockRmw"),
            ("lock addq $1, $0", "x86LockRmw"),
            ("lock subq $1, $0", "x86LockRmw"),
            ("lock andq $1, $0", "x86LockRmw"),
            ("lock orq $1, $0", "x86LockRmw"),
            ("lock xorq $1, $0", "x86LockRmw"),
            ("lock btsq $1, $0", "x86LockRmw"),
            ("lock btrq $1, $0", "x86LockRmw"),
            ("lock btcq $1, $0", "x86LockRmw"),
            ("lock; incq $0", "x86LockRmw"),
            ("LOCK INCQ $0", "x86LockRmw"),
            ("lock decq $0;", "x86LockRmw"),
        ]:
            with self.subTest(template=template):
                self.assertEqual(kind(template), expected)

    def test_dropped_lock_and_unlisted_mnemonics_are_unknown(self):
        # Without the prefix there is no locked operation to model, and
        # `xchg`/`mov`/`shift`/`not`/`neg` are not in the locked set.
        for template in (
            "cmpxchgq $3, $1", "xaddq $0, $1", "incq $0",
            "lock xchgq $1, $0", "lock movq $1, $0",
            "lock shll $1, $0", "lock shrq $1, $0",
            "lock notq $0", "lock negq $0",
        ):
            with self.subTest(template=template):
                self.assertEqual(kind(template), "unknown")

    def test_malformed_suffixes_and_shapes_are_unknown(self):
        # Doubled width suffixes, an unlisted `8` suffix, and an
        # operand-less locked instruction never classify.
        for template in (
            "lock incqq $0", "lock addqq $1, $0", "lock cmpxchgqq $1",
            "lock cmpxchg8 $1", "lock incq",
        ):
            with self.subTest(template=template):
                self.assertEqual(kind(template), "unknown")

    def test_second_instruction_and_comment_are_unknown(self):
        # A locked instruction followed by anything else is a compound
        # template, and a trailing comment is not an operand list.
        for template in (
            "lock incq $0; sti",
            r"lock incq $0\0Asti",
            "lock incq $0 # comment",
        ):
            with self.subTest(template=template):
                self.assertEqual(kind(template), "unknown")

    def test_locked_kinds_are_x86_only(self):
        for target in (ARM, ""):
            with self.subTest(target=target):
                self.assertEqual(kind("lock cmpxchgq $3, $1", target), "unknown")
                self.assertEqual(kind("lock incq $0", target), "unknown")

    def test_emission_keeps_template_and_kind_separate(self):
        # Emission keeps the template verbatim; the kind is the only
        # place the lock is recognised. Dropping `lock` changes the
        # kind but not the emission shape.
        line = ('call i64 asm sideeffect "lock cmpxchgq $3, $1", '
                '"={@ccz},=*m,={ax},r,*m,2,~{memory}"'
                "(ptr elementtype(i64) %p, i64 %v, ptr elementtype(i64) %p, i64 0)")
        ins = K.parse_one_insn(line, X86)
        self.assertIn('Callee.asm "lock cmpxchgq $3, $1" true', K.emit_insn(ins))
        self.assertEqual(json.loads(K.canon_insn(ins))["site"]["kind"], "x86LockCmpxchg")
        tampered = K.parse_one_insn(line.replace("lock ", "", 1), X86)
        self.assertIn('Callee.asm "cmpxchgq $3, $1" true', K.emit_insn(tampered))
        self.assertEqual(json.loads(K.canon_insn(tampered))["site"]["kind"], "unknown")


if __name__ == "__main__":
    unittest.main()
