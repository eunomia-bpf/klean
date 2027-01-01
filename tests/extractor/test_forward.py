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

    def test_scalar_overloads(self):
        call = dict(op="call", callee="llvm.bswap.i32", indirect=False)
        for op in ("ctlz", "cttz", "ctpop", "bitreverse", "bswap", "fshl", "fshr",
                   "umin", "umax", "smin", "smax", "abs"):
            self.assertTrue(forward.intrinsic(call | dict(callee=f"llvm.{op}.i32")))
        for name in ("llvm.bswap.i8", "llvm.ctpop.i0", "llvm.abs.i032", "llvm.ctpop.v4i32",
                     "llvm.fshl.i32.extra", "llvm.uadd.with.overflow.i32", "external"):
            self.assertFalse(forward.intrinsic(call | dict(callee=name)))
        self.assertFalse(forward.intrinsic(call | dict(indirect=True)))
        self.assertFalse(forward.intrinsic(call | dict(checked=True)))
        self.assertFalse(forward.intrinsic(call | dict(op="invoke")))

    def test_scalar_access_order(self):
        load = "  %v = load i64, ptr %p"
        call = "  %x = call i64 @llvm.bswap.i64(i64 %n)"
        store = "  store i64 %n, ptr %p"
        def plan(*body):
            return forward.solve(function("\n".join((*body, "  ret void"))))
        self.assertEqual(set(plan(load, call, store)), {"AccessOrder", "StepBound"})
        self.assertNotIn("AccessOrder", plan(store, call, load))
        self.assertFalse(plan(load, call.replace("@llvm.bswap.i64", "@external"), store))
        checked = "  %pair = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %n, i64 1)"
        self.assertEqual(set(plan(load, checked, store)), {"StepBound"})

    def test_integral_cast(self):
        body = "  %a = ptrtoint ptr %p to i32\n  ret void"
        def emit(layout):
            return extract.emit_insn(function(body, layout)["blocks"][0][1][0])
        self.assertIn("Instr.ptrCast true 32", emit("e-p:64:64"))
        for layout in ("e-p:32:32", "e-p:64:64-ni:0"):
            self.assertIn("Instr.extram", emit(layout))

    def test_whole_object_markers(self):
        body = """  %slot = alloca %pair, align 8
  call void @llvm.lifetime.start.p0(i64 16, ptr nonnull %slot)
  call void @llvm.lifetime.end.p0(i64 16, ptr %slot)
  ret void"""
        slot, start, end, _ = function(body)["blocks"][0][1]
        self.assertIn("Ty.arr 16", extract.emit_insn(slot))
        self.assertIn("Instr.lifetime true 16", extract.emit_insn(start))
        self.assertIn("Instr.lifetime false 16", extract.emit_insn(end))
        self.assertTrue(forward.intrinsic(start))
        self.assertEqual(start["callee"], "llvm.lifetime.start.p0")
        for variant in (body.replace("16,", "8,"), body.replace("16,", "-1,"),
                        body.replace("nonnull %slot", "%p"), body.replace("p0(", "p1("),
                        body.replace("align 8", "i32 2, align 8"),
                        body.replace("ptr nonnull %slot)", 'ptr %slot) [ "tag"() ]')):
            ins = function(variant)["blocks"][0][1][1]
            self.assertFalse(forward.intrinsic(ins))
            self.assertIn("Instr.call", extract.emit_insn(ins))

    def test_cast_payload(self):
        def emit(expr):
            return extract.emit_insn(function(f"  %x = {expr}\n  ret void")["blocks"][0][1][0])
        self.assertIn("Instr.ptrCast false 8 (Val.int 8 (-1))", emit("inttoptr i8 -1 to ptr"))
        self.assertIn("Instr.bitcast 64", emit("bitcast i64 %n to double"))
        self.assertIn("Instr.bitcast 32 Val.poison", emit("bitcast float poison to i32"))
        for bad in ("bitcast float 1.0 to i32", "bitcast double %n to i32",
                    "bitcast <2 x i32> %n to i64", "inttoptr i128 %n to ptr",
                    "ptrtoint ptr addrspace(1) %p to i64"):
            self.assertIn("Instr.extram", emit(bad))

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
