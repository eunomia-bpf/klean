"""LLVM switch parsing, CFG edges and executable Lean dispatch."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import extract as K
import solve


DISPATCH = """define i32 @dispatch(i8 %key) {
entry:
  switch i8 %key, label %other [
    i8 -1, label %negative
    i8 -128, label %negative
    i8 0, label %zero
    i8 27, label %positive
  ]
negative:
  ret i32 10
zero:
  ret i32 20
positive:
  ret i32 30
other:
  ret i32 40
}
"""


class SwitchTest(unittest.TestCase):
    def test_nested_attributes_preserve_unnamed_entry(self):
        fn, = K.parse_ll("""define void @transfer(ptr captures(none) initializes((0, 1), (3, 4)) %0, i8 %1) {
  switch i8 %1, label %3 [i8 0, label %4]
3:
  br label %4
4:
  %5 = phi i8 [ %1, %2 ], [ 0, %3 ]
  store i8 %5, ptr %0
  ret void
}
""")
        self.assertEqual(fn["pnames"], ["%0", "%1"])
        self.assertEqual(fn["entry_slot"], "%2")
        self.assertIn('((Val.reg "1"), "entry")', K.emit_block(fn["blocks"][-1], fn))

    def test_multiline_table_and_cfg(self):
        fn, = K.parse_ll(DISPATCH.replace("  ]", "  ], !prof !7, !dbg !8"))
        switch, = fn["blocks"][0][1]
        self.assertEqual((switch["ty"], switch["v"], switch["default"]),
                         ("i8", "%key", "%other"))
        self.assertEqual(switch["cases"], [(255, "%negative"), (128, "%negative"),
                                           (0, "%zero"), (27, "%positive")])
        self.assertEqual(solve.cfg_of_fn(fn)["edges"], [(0, 1), (0, 2), (0, 3), (0, 4)])

    def test_empty_and_boolean_tables(self):
        empty = K.parse_one_insn("switch i32 %0, label %3 [ ]")
        self.assertEqual((empty["v"], empty["default"], empty["cases"]), ("%0", "%3", []))
        bit = K.parse_one_insn("switch i1 true, label %a [i1 true, label %b i1 false, label %c]")
        self.assertEqual((bit["v"], bit["cases"]), ("1", [(1, "%b"), (0, "%c")]))

    def test_no_partial_table(self):
        for broken in ("i8 1, label %a garbage", "i8 1, label %a i32 2, label %b",
                       "i8 1, label %a i8 2, label", "i8 -1, label %a i8 255, label %b",
                       "i8 true, label %a"):
            with self.subTest(broken=broken):
                line = f"switch i8 %x, label %d [{broken}]"
                self.assertEqual(K.parse_one_insn(line)["op"], "extram")
        for selector in ("i128 %x", "i32 poison", "i32 undef"):
            self.assertEqual(K.parse_one_insn(f"switch {selector}, label %d []")["op"], "extram")

    def test_hash_includes_selector_width_and_edges(self):
        base = "switch i8 %x, label %d [i8 1, label %a]"
        variants = [base, base.replace("%x", "%y"), base.replace("i8", "i32"),
                    base.replace("1,", "2,"), base.replace("%d", "%e"), base.replace("%a", "%b")]
        self.assertEqual(len({K.canon_fn({"blocks": K.parse_fn_body([s])}) for s in variants}),
                         len(variants))

    def test_lean_dispatch(self):
        ir = DISPATCH + """define i32 @wide(i64 %key) {
entry:
  switch i64 %key, label %other [i64 -1, label %hit]
hit:
  ret i32 1
other:
  ret i32 2
}
define i32 @constant() {
entry:
  switch i8 -1, label %other [i8 -1, label %hit]
hit:
  ret i32 1
other:
  ret i32 2
}
define i32 @joined(i1 %flag) {
entry:
  br i1 %flag, label %a, label %b
a:
  br label %test
b:
  br label %test
test:
  %v = phi i8 [ -1, %a ], [ 0, %b ]
  switch i8 %v, label %other [i8 -1, label %hit]
hit:
  ret i32 1
other:
  ret i32 2
}
define i32 @implicit(i8 %0, i32 %named) {
  switch i8 %0, label %fallback [i8 0, label %join]
fallback:
  br label %join
join:
  %result = phi i32 [ 6, %fallback ], [ %named, %1 ]
  ret i32 %result
}
define i32 @explicit(i8 %0) {
entry:
  switch i8 %0, label %1 [i8 0, label %join]
1:
  br label %join
join:
  %result = phi i32 [ 6, %1 ], [ 3, %entry ]
  ret i32 %result
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "Dispatch.lean"
            with lean.open("w") as out:
                out.write("import Klean.Llvm.Semantics\nimport EnvSpec.Asm\nopen Klean.Llvm\n")
                for fn in K.iter_functions(ir):
                    K.emit_lean_fn(out, fn)
                out.write("""
#guard [255, 128, 0, 27, 12].map (fun k => runEntry fn_dispatch 8 [k]) ==
  [some 10, some 10, some 20, some 30, some 40]
#guard runEntry fn_wide 8 [18446744073709551615] == some 1
#guard runEntry fn_wide 8 [0] == some 2
#guard runEntry fn_constant 8 [] == some 1
#guard runEntry fn_joined 8 [1] == some 1
#guard runEntry fn_joined 8 [0] == some 2
#guard runEntry fn_implicit 8 [0, 3] == some 3
#guard runEntry fn_implicit 8 [1, 3] == some 6
#guard runEntry fn_explicit 8 [0] == some 3
#guard runEntry fn_explicit 8 [1] == some 6
""")
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)


if __name__ == "__main__":
    unittest.main()
