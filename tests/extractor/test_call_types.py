"""Calls keep their declared argument widths and integer return type."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


IR = """define i32 @low(i32 %x) {
entry:
  ret i32 %x
}
define i32 @closed() {
entry:
  %r = call noundef range(i32 -1, 1) i32 @low(i32 noundef -1)
  ret i32 %r
}
define i32 @external() {
entry:
  %r = call i32 @read(i32 -1, i8 signext -128, i64 -1, i1 true)
  %s = icmp eq i32 %r, -1
  %t = zext i1 %s to i32
  ret i32 %t
}
define void @others(ptr %f) {
entry:
  %a = call zeroext i1 (ptr, ...) @variadic(ptr %f, i16 -2)
  %b = call fastcc ptr @pointer()
  %c = call { i32, i32 } @pair()
  call void @sink(i32 -2)
  %d = call i128 @wide()
  %e = call i8 noundef @f8(i8 -1)
  ret void
}
"""


class CallTypeTest(unittest.TestCase):
    def test_return_types(self):
        fn = list(K.iter_functions(IR))[-1]
        calls = [i for _, _, i in K.instructions(fn) if i["op"] == "call"]
        self.assertEqual([i.get("ret_ty") for i in calls],
                         ["i1", None, None, "void", None, "i8"])

    def test_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "Calls.lean"
            with lean.open("w") as out:
                out.write("import Solver.Llvm.Symbolic.Closed\nimport EnvSpec.Asm\n"
                          "open Klean.Llvm\n")
                for fn in K.iter_functions(IR):
                    K.emit_lean_fn(out, fn)
                out.write("""
-- The callee's return width now matches the call, so the caller is admitted.
#guard (Klean.Llvm.Symbolic.Closed.select [fn_low, fn_closed]).length == 2

-- The oracle sees each literal at its declared width.
def oracle (_ : String) (ws : List Word) : Option Word :=
  if ws == [4294967295, 128, 18446744073709551615, 1] then some 4294967295 else none
#guard (runFn fn_external 8 { mem := Mem.empty, callRet := oracle }) == some (.word 1)
""")
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", lean],
                           cwd=ROOT, check=True)

    def test_void_calls(self):
        ir = """define i8 @fill() {
entry:
  %p = alloca [4 x i8]
  call void @llvm.memset.p0.i32(ptr %p, i8 65, i32 4, i1 false)
  %v = load i8, ptr %p
  ret i8 %v
}
define void @out(ptr %p) {
entry:
  call void @sink(ptr %p)
  ret void
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "Void.lean"
            with lean.open("w") as out:
                out.write("import Solver.Llvm.Semantics\nimport Solver.Llvm.Effect\nimport EnvSpec.Asm\n"
                          "open Klean.Llvm\n")
                for fn in K.iter_functions(ir):
                    K.emit_lean_fn(out, fn)
                out.write("""
-- The emitted intrinsic writes the local object.
#guard (runFn fn_fill 8 { mem := Mem.empty }) == some (.word 65)

-- An unknown void callee is not a no-op, even with a word oracle.
#guard (runFn fn_out 8 { mem := Mem.empty, callRet := fun _ _ => some 0 }) == none
""")
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", lean],
                           cwd=ROOT, check=True)


if __name__ == "__main__":
    unittest.main()
