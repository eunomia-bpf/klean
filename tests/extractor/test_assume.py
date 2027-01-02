"""`llvm.assume` is one step which is undefined unless its condition holds."""

from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import dispatch
import forward
import ssa
import extract as K

BUNDLE = ' [ "nonnull"(ptr null) ]'
# LLVM also accepts a space between the tag and its operands.
SPACED_BUNDLE = ' [ "nonnull" (ptr null) ]'
# The list may also open on a later line, with or without an attribute group.
SPLIT_BUNDLES = ['\n  #0' + BUNDLE, '\n ' + BUNDLE, ' #0\n ' + BUNDLE,
                 '\n  #0\n  ; note\n  [\n    "nonnull"(ptr null) ]']


def parse(callee, condition="%c", bundle=""):
    fn, = K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                     "define i64 @run(ptr %p, i64 %x) {\nentry:\n"
                     "  %c = icmp ult i64 %x, 8\n"
                     f"  call void @{callee}(i1 {condition}){bundle}\n"
                     "  %v = load i64, ptr %p, align 8\n"
                     "  ret i64 %v\n}\n")
    return fn


def definition(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def returning(condition, bundle=""):
    fn, = K.parse_ll("define i64 @run(i64 %x) {\nentry:\n"
                     "  %c = icmp ult i64 %x, 8\n"
                     "  %bad = add nuw i1 true, true\n"
                     f"  call void @llvm.assume(i1 {condition}){bundle}\n"
                     "  ret i64 7\n}\n")
    return definition(fn)


class Assume(unittest.TestCase):
    def test_local_step_checks(self):
        fn = parse("llvm.assume")
        text = definition(fn)
        self.assertNotIn("llvm.assume", text)
        call = fn["blocks"][0][1][1]
        self.assertTrue(forward.intrinsic(call))
        plans = ssa.plans(fn)
        self.assertIn("read_only", plans)
        self.assertIn("step_bounds", plans)
        ssa.check([(dict(name=fn["name"]), text, plans)])

    def test_condition_guards_execution(self):
        cases = [("true", "", [0], "some 7"), ("%c", "", [3], "some 7"),
                 ("%c", "", [9], "none"), ("false", "", [0], "none"),
                 ("poison", "", [0], "none"), ("undef", "", [0], "none"),
                 ("%bad", "", [0], "none"), ("true", BUNDLE, [0], "none"),
                 ("true", SPACED_BUNDLE, [0], "none")]
        cases += [("true", bundle, [0], "none") for bundle in SPLIT_BUNDLES]
        source = ["import Solver.Llvm.Semantics", "open Klean.Llvm"]
        for i, (condition, bundle, args, want) in enumerate(cases):
            source.append(f"namespace Case{i}\n{returning(condition, bundle)}\n"
                          f"example : runEntry fn_run 1 {args} = {want} := by decide +kernel\n"
                          f"end Case{i}")
        with tempfile.NamedTemporaryFile("w", suffix=".lean") as out:
            out.write("\n".join(source) + "\n")
            out.flush()
            run = subprocess.run(["lake", "env", "lean", "-j1", out.name], cwd=ROOT,
                                 capture_output=True, text=True)
        self.assertEqual(0, run.returncode, run.stdout + run.stderr)

    def test_bundle_is_unsupported(self):
        fn = parse("llvm.assume", "true", BUNDLE)
        self.assertIn('Instr.extram "unsupported assumption"', definition(fn))
        self.assertFalse(forward.intrinsic(fn["blocks"][0][1][1]))
        self.assertNotIn("read_only", ssa.plans(fn))

    def test_split_layouts_keep_the_bundle(self):
        joined = parse("llvm.assume", "true", BUNDLE)["blocks"][0][1]
        for bundle in SPLIT_BUNDLES:
            with self.subTest(bundle=bundle):
                split = parse("llvm.assume", "true", bundle)["blocks"][0][1]
                self.assertEqual(len(joined), len(split))
                self.assertEqual(joined[1]["bundles"], split[1]["bundles"])
        # A lone attribute group adds neither a bundle nor an instruction.
        plain = parse("llvm.assume", "true", "\n  #0")["blocks"][0][1]
        self.assertEqual(parse("llvm.assume", "true")["blocks"][0][1], plain)

    def test_incomplete_calls_are_unsupported(self):
        for call in ("void @llvm.assume()", "void @llvm.assume(i1 true, i1 false)",
                     "void @llvm.assume(i1 true false)", "void @llvm.assume(i8 %x)",
                     "void @llvm.assume(i1 range(i1 0, 1) true)",
                     "void @llvm.assume(i1 true) false", "i1 @llvm.assume(i1 true)"):
            with self.subTest(call=call):
                fn, = K.parse_ll(f"define void @run(i8 %x) {{\nentry:\n  call {call}\n  ret void\n}}\n")
                self.assertIn('Instr.extram "unsupported assumption"', definition(fn))
                self.assertFalse(forward.intrinsic(fn["blocks"][0][1][0]))

    def test_noreturn_group_and_unread_bracket_decline(self):
        # `attributes #0 = { noreturn }` makes the block unreachable; the
        # plain guard would allow paths LLVM proves dead.
        fn, = K.parse_ll("define i32 @f(i1 %c) {\nentry:\n"
                         "  call void @llvm.assume(i1 %c) #0\n  ret i32 7\n}\n"
                         "attributes #0 = { noreturn }\n")
        ins = fn["blocks"][0][1][0]
        self.assertIn('Instr.extram "unsupported assumption"', definition(fn))
        self.assertFalse(forward.intrinsic(ins))
        self.assertIsNone(dispatch.candidate("unit.c", fn, False))
        # A non-noreturn group keeps the ordinary guard.
        plain, = K.parse_ll("define i32 @f(i1 %c) {\nentry:\n"
                            "  call void @llvm.assume(i1 %c) #0\n  ret i32 7\n}\n"
                            "attributes #0 = { }\n")
        self.assertTrue(forward.intrinsic(plain["blocks"][0][1][0]))
        # `[i32 1]` is rejected by `llvm-as` but must not read as no bundle.
        bad, = K.parse_ll("define i32 @f() {\nentry:\n"
                          "  call void @llvm.assume(i1 true) [i32 1]\n  ret i32 7\n}\n")
        self.assertIn('Instr.extram "unsupported assumption"', definition(bad))
        self.assertFalse(forward.intrinsic(bad["blocks"][0][1][0]))
        self.assertIsNone(dispatch.candidate("unit.c", bad, False))

    def test_dispatch_declines_unsupported(self):
        for condition, bundle, admitted in (("%c", "", True), ("true", "", True),
                                            ("true", BUNDLE, False),
                                            ("true", SPACED_BUNDLE, False), ("1", "", False),
                                            *(("true", b, False) for b in SPLIT_BUNDLES),
                                            ("0", "", False)):
            with self.subTest(condition=condition, bundle=bundle):
                fn, = K.parse_ll("define void @run(i64 %x) {\nentry:\n"
                                 "  %c = icmp ult i64 %x, 8\n"
                                 f"  call void @llvm.assume(i1 {condition}){bundle}\n"
                                 "  br i1 %c, label %a, label %b\n"
                                 "a:\n  ret void\nb:\n  ret void\n}\n")
                self.assertEqual(admitted, forward.intrinsic(fn["blocks"][0][1][1]))
                item = dispatch.candidate("unit.c", fn, False)
                self.assertEqual(admitted, item is not None)
                if item is not None:
                    dispatch.flow_cache.run_lean(dispatch.certificates([item]), 1,
                                                 dispatch.flow_cache.MEMORY_MIB)

    def test_dispatch_ignores_register_spelling(self):
        fn, = K.parse_ll("define void @run(i1 %Instr.extram) {\nentry:\n"
                         "  br i1 %Instr.extram, label %a, label %b\n"
                         "a:\n  ret void\nb:\n  ret void\n}\n")
        self.assertIsNotNone(dispatch.candidate("unit.c", fn, False))

    def test_other_intrinsics_stay_calls(self):
        self.assertIn('Callee.fn "llvm.other"', definition(parse("llvm.other")))


if __name__ == "__main__":
    unittest.main()
