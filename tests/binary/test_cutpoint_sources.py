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

    def test_unlinked_singleton(self):
        elf, work = self.pair("")
        (work / "linked.ll").unlink()
        with self.assertRaisesRegex(ValueError, "conflicting source"):
            cp.extract_rows(elf, work, ["probe"])

    def test_pointer_comparison(self):
        # With both arguments zero the entry comparison must take the
        # same branch for null and for the second pointer. An external
        # tag on only one operand would change that observation.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            ir, elf = work / "probe.ll", work / "image"
            for rhs in ["null", "%other"]:
                ir.write_text(f"""target triple = "x86_64-unknown-linux-gnu"
define ptr @probe(ptr %p, ptr %other) {{
entry:
  %eq = icmp eq ptr %p, {rhs}
  br i1 %eq, label %exit, label %loop
loop:
  %cur = phi ptr [ %p, %entry ], [ %next, %loop ]
  %next = getelementptr i8, ptr %cur, i64 1
  %v = load i8, ptr %cur
  %done = icmp eq i8 %v, 0
  br i1 %done, label %exit, label %loop
exit:
  ret ptr %p
}}
define i32 @main() {{
  %v = call ptr @probe(ptr null, ptr null)
  %fail = icmp ne ptr %v, null
  %status = zext i1 %fail to i32
  ret i32 %status
}}
""")
                subprocess.run([shutil.which("clang-19") or "clang", "-target", "x86_64-linux-gnu",
                                "-no-pie", ir, "-o", elf], check=True)
                subprocess.run([elf], check=True)
                row, = cp.extract_rows(elf, work, ["probe"])
                if rhs == "null":
                    with self.assertRaisesRegex(ValueError, "incompatible pointer"):
                        cp.propose(row)
                else:
                    self.assertFalse(cp.propose(row)[1])

    def test_custom_abi_definition(self):
        elf, work = self.pair("__attribute__((ms_abi))")
        with self.assertRaisesRegex(ValueError, "unsupported argument placement"):
            cp.extract_rows(elf, work, ["probe"])


if __name__ == "__main__":
    unittest.main()
