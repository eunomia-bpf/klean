"""Regression cases for sparse joins, cutpoint ranking and ABI lowering."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
import forward
from summary import extract


def function(body, layout="e-p:64:64-i64:64"):
    fn, = extract.iter_functions(f"""
target datalayout = "{layout}"
%pair = type {{ i8, i64 }}
define void @run(ptr %p, i64 %n, i1 %cond) {{
entry:
{body}
}}
""")
    return fn


class Forward(unittest.TestCase):
    def test_phi_retry(self):
        body = """
  br label %head
head:
  %i = phi i8 [ 0, %entry ], [ %inc, %body ]
  %again = icmp ult i8 %i, 31
  br i1 %again, label %body, label %exit
body:
  %inc = add nuw i8 %i, 1
  br label %head
exit:
  ret void"""
        plans = forward.search(function(body))
        self.assertIn("cuts", plans["Dispatch"])
        self.assertNotIn("StepBound", plans)
        bad = body.replace("%inc, %body", "poison, %body")
        self.assertNotIn("Dispatch", forward.search(function(bad)))

    def test_back_edge_changes_order(self):
        body = """
  br label %loop
loop:
  %r = load i64, ptr %p
  store i64 %n, ptr %p
  br i1 %cond, label %loop, label %exit
exit:
  ret void"""
        plan = forward.solve(function(body))
        self.assertEqual(set(plan), {"DefinedStores", "Dispatch"})
        single = forward.solve(function(body.replace("br i1 %cond, label %loop,", "br")))
        self.assertIn("AccessOrder", single)
        self.assertEqual(single["StepBound"][1], 5)

    def test_join(self):
        body = """
  br i1 %cond, label %write, label %read
write:
  store i64 7, ptr %p
  br label %read
read:
  %r = load i64, ptr %p
  ret void"""
        plan = forward.solve(function(body))
        self.assertNotIn("AccessOrder", plan)
        self.assertEqual(plan["StepBound"][1], 5)
        self.assertNotIn("DefinedStores", forward.solve(function(body.replace("i64 7", "i64 poison"))))

    def test_external_is_not_a_summary(self):
        body = "  %x = call i64 @unknown(i64 %n)\n  ret void"
        self.assertFalse(forward.solve(function(body)))
        self.assertIn("StepBound", forward.solve(function(body.replace("@unknown", "@llvm.bswap.i64"))))

    def test_integral_cast(self):
        body = "  %a = ptrtoint ptr %p to i32\n  ret void"
        def emit(layout):
            return extract.emit_insn(function(body, layout)["blocks"][0][1][0])
        self.assertIn("Instr.trunc 64 32", emit("e-p:64:64"))
        for layout in ("e-p:32:32", "e-p:64:64-ni:0"):
            self.assertIn("Instr.extram", emit(layout))

    def test_outer_stride(self):
        body = """  %a = getelementptr %pair, ptr %p, i64 2, i32 1
  %b = getelementptr %pair, ptr %p, i64 %n
  ret void"""
        a, b, _ = function(body)["blocks"][0][1]
        self.assertEqual(a["byte_offset"], 40)
        self.assertIn("Ty.arr 16 (Ty.i 8)", extract.emit_insn(b))
        for ins in function(body, "e-p:64:64:64:32")["blocks"][0][1][:2]:
            self.assertIn("Instr.extram", extract.emit_insn(ins))
        special = body.replace(", ptr %p,", ", ptr addrspace(1) %p,")
        for ins in function(special, "e-p:64:64-p1:32:32")["blocks"][0][1][:2]:
            self.assertIn("Instr.extram", extract.emit_insn(ins))


if __name__ == "__main__":
    unittest.main()
