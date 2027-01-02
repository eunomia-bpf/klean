"""Negative soundness tests for returns and terminators the main negative
suites do not pin: poison/undef/null/void returns must survive extraction
verbatim (never rewritten to a word or to `ret none`), a duplicate `switch`
case or an over-wide selector drops the function to `extram`/`unreachable`,
and a tampered step-bound limit is rejected by the Lean checker. Each
rejection is paired with the untampered form."""

import os
import shutil
import subprocess
import sys
import unittest
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K


def module_text(body, decl="define i32 @f(i32 %x)"):
    return ('target datalayout = "e-p:64:64-i64:64"\n'
            f"{decl} {{\nentry:\n{body}\n}}\n")


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll(module_text(body, decl))[0]


def llvm_asm():
    for name in ("clang", "clang-19"):
        if (path := shutil.which(name)):
            return path
    return None


def assert_valid_ir(case, text):
    clang = llvm_asm()
    if clang is None:
        case.skipTest("no clang available to verify the fixture")
    result = subprocess.run([clang, "-x", "ir", "-c", "-", "-o", os.devnull],
                            input=text, capture_output=True, text=True)
    if result.returncode != 0:
        case.fail(f"fixture is not valid LLVM IR ({clang} -x ir):\n"
                  f"{result.stderr.strip()}\n--- fixture ---\n{text}")


def valid_parse(case, body, decl="define i32 @f(i32 %x)"):
    text = module_text(body, decl)
    assert_valid_ir(case, text)
    return K.parse_ll(text)[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeReturns(unittest.TestCase):
    def test_poison_return_is_not_a_word(self):
        # A poison return must reach Lean as `Val.poison`; rewriting it to
        # `ret none` would make the semantics accept a word 0.
        fn = valid_parse(self, "  ret i32 poison")
        self.assertEqual([ins["op"] for _, block in fn["blocks"] for ins in block],
                         ["ret"])
        self.assertIn("Term.ret (some (Val.poison))", emit(fn))

    def test_undef_return_is_not_void(self):
        fn = valid_parse(self, "  ret i32 undef")
        self.assertIn("Term.ret (some (Val.undef))", emit(fn))
        self.assertNotIn("Term.ret none", emit(fn))

    def test_null_return_keeps_null(self):
        fn = valid_parse(self, "  ret ptr null", decl="define ptr @f(i32 %x)")
        self.assertIn("Term.ret (some (Val.null))", emit(fn))

    def test_void_return_is_ret_none(self):
        fn = valid_parse(self, "  ret void", decl="define void @f(i32 %x)")
        self.assertIn("Term.ret none", emit(fn))

    def test_gate_rejects_unbound_return_register(self):
        # `%missing` is never defined, so the fixture is invalid IR; the
        # gate must fail before any plan could credit the bad return.
        with self.assertRaises(AssertionError):
            assert_valid_ir(self, module_text("  ret i32 %missing"))


class NegativeSwitchCases(unittest.TestCase):
    def test_duplicate_case_drops_to_extram(self):
        # The assembler rejects duplicate case values, so the rejection is
        # pinned at the parser: `parse_switch` must refuse the table rather
        # than keep the first case and drop the second edge.
        with self.assertRaises(AssertionError):
            assert_valid_ir(self, module_text(
                "  switch i32 %x, label %d [ i32 1, label %one, i32 1, label %two ]\n"
                "d:\n  ret i32 0\none:\n  ret i32 1\ntwo:\n  ret i32 2"))
        fn = parse("  switch i32 %x, label %d [ i32 1, label %one, i32 1, label %two ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1\ntwo:\n  ret i32 2")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "extram")
        self.assertIn("Term.unreachable", emit(fn))
        self.assertEqual(ssa.plans(fn), {})
        self.assertEqual(ssa.returning_plans(fn), {})

    def test_overwide_switch_selector_drops_to_extram(self):
        # The evaluator compares 64-bit words, so an i128 selector must be
        # refused rather than truncated silently.
        fn = valid_parse(self,
                         "  switch i128 %x, label %d [ i128 1, label %one ]\n"
                         "d:\n  ret i32 0\none:\n  ret i32 1",
                         decl="define i32 @f(i128 %x)")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "extram")
        self.assertEqual(ssa.plans(fn), {})

    def test_negative_case_masks_to_unsigned(self):
        # A negative case value is the masked unsigned word, matching the
        # evaluator's 64-bit comparison.
        fn = valid_parse(self,
                         "  switch i32 %x, label %d [ i32 -1, label %neg ]\n"
                         "d:\n  ret i32 0\nneg:\n  ret i32 1")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
        self.assertIn("{ value := 4294967295, target := \"neg\" }", emit(fn))

    def test_poison_branch_condition_is_not_defaulted(self):
        # The extractor keeps a poison condition as `Val.poison`; only the
        # semantics may reject it, never a rewritten constant branch.
        fn = valid_parse(self,
                         "  br i1 poison, label %a, label %b\na:\n  ret i32 1\nb:\n  ret i32 0")
        self.assertIn("Term.cbr Val.poison", emit(fn))


class NegativeBoundTampering(unittest.TestCase):
    def test_tampered_step_bound_limit_rejected(self):
        # The limit is exact: one step too few or too many both break the
        # certificate the checker replays.
        fn = parse("  %y = add i32 %x, 1\n  %z = mul i32 %y, 2\n  ret i32 %z")
        good = ssa.plans(fn)["step_bounds"]
        ssa.check([(dict(name=fn["name"]), emit(fn), {"step_bounds": good})])
        for tampered in (good["limit"] - 1, good["limit"] + 1):
            with self.assertRaises(Exception, msg=f"limit {tampered}"):
                ssa.check([(dict(name=fn["name"]), emit(fn),
                            {"step_bounds": {**good, "limit": tampered}})])


if __name__ == "__main__":
    unittest.main()
