"""LLVM 19 assembly and bitcode must describe the same executable SSA."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract


MODULE = r'''
target datalayout = "e-p:64:64-i64:64"
%struct.S = type { i8, [3 x i32] }
declare void @llvm.assume(i1)
declare i32 @f(i32)
define i32 @run(ptr, i32, ptr) {
  %4 = add nuw nsw i32 %1, 08
  %5 = lshr exact i32 %4, 1
  %6 = or disjoint i32 %5, -2147483648
  %7 = zext nneg i32 %5 to i64
  %8 = icmp ult i64 %7, 12
  call void @llvm.assume(i1 %8)
  %9 = getelementptr inbounds %struct.S, ptr %0
    , i64 0, i32 1, i64 2
  store atomic i32 %6, ptr %9 release, align 4
  %10 = load atomic i32, ptr %9 acquire, align 4
  %11 = call i32 %2(i32 %10), !callees !0
  ret i32 %11
}
!0 = !{ptr @f}
'''


class LLVMReader(unittest.TestCase):
    def roundtrip(self, path):
        with tempfile.TemporaryDirectory() as tmp:
            bc = Path(tmp) / "module.bc"
            subprocess.run(["llvm-as-19", path, "-o", bc], check=True)
            text = extract.extract_file(path)
            dump = subprocess.check_output([extract._READER, path])
            self.assertTrue(json.loads(dump)["native"])
            self.assertEqual(dump, subprocess.check_output([extract._READER, bc]))
            self.assertEqual(text, extract.extract_file(bc))
            self.assertEqual(text, extract.parse_module_text(path.read_text()))
            return text

    def test_truncated_bitcode_is_not_a_fragment(self):
        with tempfile.TemporaryDirectory() as tmp:
            bc = Path(tmp) / "broken.bc"
            bc.write_bytes(b"BC\xc0\xde")
            with self.assertRaises(ValueError):
                extract.extract_file(bc)

    def test_module_comments(self):
        source = '; module\nsource_filename = "a;b" ; name\ndefine void @f() { ret void }\n'
        self.assertEqual(extract.strip_comment(source),
                         '\nsource_filename = "a;b" \ndefine void @f() { ret void }\n')

    def test_intrinsic_declaration_range(self):
        fn, = extract.parse_ll("""
define i32 @pop(i32 %x) {
  %v = call range(i32 0, 5) i32 @llvm.ctpop.i32(i32 %x)
  ret i32 %v
}
declare range(i32 0, 33) i32 @llvm.ctpop.i32(i32)
""")
        call = fn["blocks"][0][1][0]
        self.assertEqual(call["call_ranges"], [["32", "0", "5"], ["32", "0", "33"]])

    def test_typed_instructions(self):
        with tempfile.TemporaryDirectory() as tmp:
            ll = Path(tmp) / "module.ll"
            ll.write_text(MODULE)
            fn, = self.roundtrip(ll)
        ins = {i["op"]: i for _, _, i in extract.instructions(fn)}
        self.assertEqual(fn["entry_slot"], "%3")
        self.assertTrue(ins["add"]["flags"]["nsw"])
        self.assertTrue(ins["add"]["flags"]["nuw"])
        self.assertTrue(ins["lshr"]["flags"]["exact"])
        self.assertTrue(ins["or"]["flags"]["disjoint"])
        self.assertTrue(ins["zext"]["flags"]["nneg"])
        self.assertEqual(ins["gep"]["byte_offset"], 12)
        self.assertEqual(ins["call"]["callees"], ("f",))
        self.assertIn("acquire", ins["load"]["raw"])
        self.assertIn("release", ins["store"]["raw"])

    @unittest.skipUnless(os.getenv("LKM_TARGET_DIR"), "requires LKM_TARGET_DIR")
    def test_linux_modules(self):
        for name in ("snapshot", "snapshot-sleep", "dummy-irq", "kobject-example"):
            with self.subTest(module=name):
                self.assertTrue(self.roundtrip(Path(os.environ["LKM_TARGET_DIR"]) / (name + ".ll")))
