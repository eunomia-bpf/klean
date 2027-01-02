"""REX.W range for the linked function-address MOV proposer (#1882)."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import pointers

ADDR = bytes.fromhex("0010400000000000")  # 0x401000, little-endian


def movabs(rex, low=0xb8, imm=ADDR):
    return bytes([rex, low]) + imm


def mov_c7(rex, modrm=0xc0, imm=bytes.fromhex("00104000")):
    return bytes([rex, 0xc7, modrm]) + imm


class AddressMoveRex(unittest.TestCase):
    def test_redundant_rex_x_and_r_movabs(self):
        # 0x4a/0x4c/0x4d set only X or R bits the decoder ignores for
        # the B8+rd register; the B bit alone extends the register.
        self.assertEqual(pointers.address_move(movabs(0x48)), ("rax", 0x401000))
        self.assertEqual(pointers.address_move(movabs(0x4a)), ("rax", 0x401000))
        self.assertEqual(pointers.address_move(movabs(0x4c)), ("rax", 0x401000))
        self.assertEqual(pointers.address_move(movabs(0x4d)), ("r8", 0x401000))
        self.assertEqual(pointers.address_move(movabs(0x49)), ("r8", 0x401000))
        self.assertEqual(pointers.address_move(movabs(0x4b)), ("r8", 0x401000))

    def test_redundant_rex_c7_form(self):
        self.assertEqual(pointers.address_move(mov_c7(0x48)), ("rax", 0x401000))
        self.assertEqual(pointers.address_move(mov_c7(0x49)), ("r8", 0x401000))
        self.assertEqual(pointers.address_move(mov_c7(0x4a)), ("rax", 0x401000))
        self.assertEqual(pointers.address_move(mov_c7(0x4b)), ("r8", 0x401000))

    def test_non_w_rex_and_wrong_opcode_rejected(self):
        # 0x40-0x47 are 32-bit forms: no 64-bit address load.
        self.assertIsNone(pointers.address_move(movabs(0x40)))
        self.assertIsNone(pointers.address_move(movabs(0x47)))
        # Operand-size prefix is not a REX byte.
        self.assertIsNone(pointers.address_move(movabs(0x66)))
        # REX.W with a non-immediate opcode proposes nothing.
        self.assertIsNone(pointers.address_move(bytes([0x48, 0x8b, 0xc0])))
        self.assertIsNone(pointers.address_move(b""))


if __name__ == "__main__":
    unittest.main()
