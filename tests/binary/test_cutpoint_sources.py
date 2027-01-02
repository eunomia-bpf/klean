"""Resolve duplicate IR names against a linked ELF, without external fixtures."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "solver/isa"))
import cutpoint_tv as cp


class SourceTest(unittest.TestCase):
    def pair(self, attr):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        cc = [shutil.which("clang-19") or "clang", "-target", "x86_64-linux-gnu", "-g", "-O1"]
        for unit, prefix, value in [("linked", attr, 17), ("other", "", 42)]:
            src = work / (unit + ".c")
            src.write_text(f"""{prefix} unsigned long probe(unsigned long *a, unsigned long n) {{
  unsigned long sum = {value};
  for (unsigned long i = 0; i < n; ++i) sum += a[i];
  return sum;
}}
""")
            subprocess.run([*cc, "-S", "-emit-llvm", src, "-o", src.with_suffix(".ll")],
                           check=True)
        elf = work / "image"
        subprocess.run([*cc, "-no-pie", "-nostdlib", "-Wl,-e,probe", work / "linked.ll",
                        "-o", elf], check=True)
        return elf, work

    def test_hidden_definition(self):
        elf, work = self.pair('__attribute__((visibility("hidden")))')
        row, = cp.extract_rows(elf, work, ["probe"])
        self.assertIn(" hidden ", row["fn"]["header"])
        self.assertIn("(Val.int 64 (17))", row["body"])
        self.assertNotIn("(Val.int 64 (42))", row["body"])
        shutil.copyfile(work / "linked.ll", work / "duplicate.ll")
        with self.assertRaisesRegex(ValueError, "expected one source definition"):
            cp.extract_rows(elf, work, ["probe"])

    def test_quoted_linked_definition(self):
        elf, work = self.pair("")
        linked = work / "linked.ll"
        linked.write_text(linked.read_text().replace("@probe(", '@"probe"('))
        row, = cp.extract_rows(elf, work, ["probe"])
        self.assertIn("(Val.int 64 (17))", row["body"])
        self.assertNotIn("(Val.int 64 (42))", row["body"])

    def test_memory_effects(self):
        def profile(op):
            text = f"""define void @probe(ptr %p) {{
  %v = {op}
  ret void
}}
"""
            (_, fn), = cp.tv.extract.named_definitions(text, ["probe"])
            return cp.read_profile(fn)

        self.assertEqual(profile("load i64, ptr %p"), "plain")
        self.assertEqual(profile("load volatile ptr, ptr %p"), "volatileAsPlain")
        for op in ["load volatile i64, ptr %p", "load atomic ptr, ptr %p acquire, align 8"]:
            with self.subTest(op=op), self.assertRaisesRegex(ValueError, "unsupported memory access"):
                profile(op)

    def test_custom_abi_definition(self):
        elf, work = self.pair("__attribute__((ms_abi))")
        with self.assertRaisesRegex(ValueError, "unsupported argument placement"):
            cp.extract_rows(elf, work, ["probe"])


if __name__ == "__main__":
    unittest.main()
