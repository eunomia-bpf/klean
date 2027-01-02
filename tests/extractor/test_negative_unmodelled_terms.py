"""Negative soundness tests for unmodelled terminators and instructions:
an `invoke`, `landingpad`, `resume`, `catchswitch`, `catchret`,
`cleanupret`, `indirectbr`, `atomicrmw` or `cmpxchg` must never be
lowered to a plain branch, a call or a load/store a checker could
accept. Each degrades to `Instr.extram` and `Term.unreachable` in the
emitted function, while a plain `call` and `br` next to them keep their
real forms. The parse-level op is pinned too, so a refusal is
attributable to the emission, not to a parse that already collapsed
the shape.
"""

from io import StringIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x, ptr %p)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def first_op(fn):
    return fn["blocks"][0][1][0]["op"]


class NegativeUnmodelledTerms(unittest.TestCase):
    def test_invoke_drops_to_extram_and_unreachable(self):
        # An `invoke` has an unwind edge the scalar model does not
        # track: it must not become a plain call or branch, whether or
        # not it returns a value.
        for body in (
                "  invoke void @ext(i32 %x) to label %ok unwind label %err\n"
                "ok:\n  ret i32 %x\nerr:\n  ret i32 0",
                "  %r = invoke i32 @f(i32 %x) to label %ok unwind label %bad\n"
                "ok:\n  ret i32 %x\nbad:\n  ret i32 0"):
            with self.subTest(body=body):
                fn = parse(body)
                self.assertEqual(first_op(fn), "invoke")
                out = emit(fn)
                self.assertIn('Instr.extram "invoke" 0 Val.undef Val.undef', out)
                self.assertIn("Term.unreachable", out)
                self.assertNotIn("Instr.call", out)
                self.assertNotIn("Term.br", out)
                self.assertNotIn("Term.cbr", out)
                self.assertNotIn("Term.callbr", out)

    def test_landingpad_drops_to_extram_not_a_jump(self):
        # A `landingpad` needs exception dispatch: the instruction
        # degrades to `extram`, while a following plain `ret` keeps its
        # own terminator (the refusal is the instruction, not the block).
        out = emit(parse(
            "  %lp = landingpad { ptr, i32 } cleanup catch ptr @__cxa_begin_catch\n"
            "  ret i32 %x"))
        self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
        self.assertIn("Term.ret", out)
        self.assertNotIn("Term.br", out)
        self.assertNotIn("Term.callbr", out)

    def test_exception_terminators_drop_to_unreachable(self):
        # `resume` and `catchswitch` need exception dispatch, and
        # `catchret`/`cleanupret` return into a handler the model does
        # not track: each is the block's terminator, so it becomes
        # `Term.unreachable`, never a jump.
        for body in (
                "  resume { ptr, i32 } %lp\n  ret i32 %x",
                "  catchswitch within %lp to label %pad [catch ptr @__cxa_begin_catch]\n"
                "pad:\n  ret i32 %x",
                "  catchret from %lp to label %pad\npad:\n  ret i32 %x",
                "  cleanupret from %lp\n  ret i32 %x"):
            with self.subTest(body=body):
                out = emit(parse(body))
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
                self.assertIn("Term.unreachable", out)
                self.assertNotIn("Term.br", out)
                self.assertNotIn("Term.cbr", out)
                self.assertNotIn("Term.callbr", out)
        # The parse keeps the distinct exception ops, so the refusal is
        # at emission; `catchret`/`cleanupret` already collapse at parse.
        self.assertEqual(first_op(parse(
            "  %lp = landingpad { ptr, i32 } cleanup\n  ret i32 %x")), "landingpad")
        self.assertEqual(first_op(parse("  resume { ptr, i32 } %lp\n  ret i32 %x")),
                         "resume")
        self.assertEqual(first_op(parse(
            "  catchswitch within %lp to label %pad [catch ptr @__cxa_begin_catch]\n"
            "pad:\n  ret i32 %x")), "catchswitch")
        self.assertEqual(first_op(parse("  catchret from %lp to label %pad\n"
                                        "pad:\n  ret i32 %x")), "extram")
        self.assertEqual(first_op(parse("  cleanupret from %lp\n  ret i32 %x")),
                         "extram")

    def test_indirectbr_drops_to_extram_and_unreachable(self):
        # The address and destinations stay in the fingerprint, but the
        # emitted block must not jump: no plain branch or `callbr`.
        fn = parse("  indirectbr ptr %p, [label %ok, label %err]\n"
                   "ok:\n  ret i32 %x\nerr:\n  ret i32 0")
        self.assertEqual(first_op(fn), "extram")
        self.assertEqual(fn["blocks"][0][1][0]["targets"], ["%ok", "%err"])
        out = emit(fn)
        self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
        self.assertIn("Term.unreachable", out)
        self.assertNotIn("Term.br", out)
        self.assertNotIn("Term.callbr", out)

    def test_atomic_and_cmpxchg_drop_to_extram(self):
        # Atomic operations carry ordering and old-value semantics the
        # model does not have: they must not become loads, stores or
        # calls, even though the block still returns.
        for body in ("  %r = atomicrmw add ptr %p, i32 1 seq_cst\n  ret i32 %x",
                     "  %r = cmpxchg ptr %p, i32 0, i32 1 seq_cst seq_cst\n  ret i32 %x"):
            with self.subTest(body=body):
                out = emit(parse(body))
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
                self.assertNotIn("Instr.load", out)
                self.assertNotIn("Instr.store", out)
                self.assertNotIn("Instr.call", out)

    def test_modelled_neighbours_still_emit(self):
        # The refusals above are attributable to the unmodelled shape:
        # a plain call, a plain branch and `unreachable` keep their
        # real emissions next to them.
        out = emit(parse("  %r = call i32 @f(i32 %x)\n  ret i32 %x"))
        self.assertIn('Instr.call { callee := Callee.fn "f"', out)
        out = emit(parse("  br label %ok\nok:\n  ret i32 %x"))
        self.assertIn('Term.br "ok"', out)
        self.assertIn("Term.unreachable", emit(parse("  unreachable")))


if __name__ == "__main__":
    unittest.main()
