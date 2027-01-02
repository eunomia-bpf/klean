"""Regression tests for the Lean comment/string tracking in check_generic_only.

The guard must report a forbidden construct exactly where it appears in real
code: nested block comments keep their depth, and delimiters inside string
literals or line comments must not change the comment state.
"""

import ast
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import importlib.util

_spec = importlib.util.spec_from_file_location(
    "check_generic_only", ROOT / "scripts" / "check_generic_only.py")
# Loading the module runs its checks over the tree; it exits non-zero on any
# failure, so a successful import also proves the tree itself is clean.
check_generic_only = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(check_generic_only)

def flagged(lines):
    # Exercise the production detectors themselves, not copies of their
    # patterns: single-line constructs via `bad_kw`, and `axiom`/`opaque`
    # declarations via `find_decl_keywords`.
    return sorted(
        [lineno for lineno, code in check_generic_only.lean_code_lines(lines)
         if check_generic_only.bad_kw.search(code)]
        + [lineno for lineno, _ in check_generic_only.find_decl_keywords(lines)])


class LayerTest(unittest.TestCase):
    def test_lower_layers(self):
        for layer in check_generic_only.LOWER:
            for code in ("import Solver.EndToEnd", "public import Solver.EndToEnd.Dispatch",
                         "import all\n Solver.EndToEnd.LinkedPointer"):
                self.assertTrue(list(check_generic_only.check_layer(f"{layer}/New", code)))

    def test_layering_forbidden_pairs(self):
        check = check_generic_only.check_layer
        for top in ("Core", "Machine", "Isa"):
            for target in ("Solver.Llvm", "Solver.Llvm.Memory",
                           "Solver.Llvm.Symbolic.Reader", "Extractor.Core",
                           "Extractor", "Solver.Extractor.Core"):
                self.assertTrue(
                    list(check(f"{top}/New", f"import {target}")),
                    f"{top} -> {target}")
        for target in ("Solver.Isa", "Solver.Isa.Jit.Elf",
                       "Solver.Isa.X86", "Solver.Isa.Arm", "X86.Semantics", "Arm.Exec"):
            self.assertTrue(list(check("Llvm/New", f"import {target}")), target)

    def test_layering_modifiers_and_line_breaks(self):
        check = check_generic_only.check_layer
        for code in ("public import Solver.Llvm.Memory",
                     "private import Solver.Llvm.Memory",
                     "import all\n Solver.Llvm.Memory",
                     "import all\n Solver.Isa.Jit.Elf",
                     "import Solver.Llvm\n.Symbolic"):
            self.assertTrue(list(check("Machine/New" if "Llvm" in code else "Llvm/New", code)), code)

    def test_layering_allowed(self):
        check = check_generic_only.check_layer
        for module, code in (
                ("Llvm/Effect", "import Solver.Core"),
                ("Llvm/Effect", "import Solver.Core.State"),
                ("Llvm/Effect", "import Solver.Machine.Image"),
                ("Core/State", "import Solver.Machine.Image"),
                ("Machine/Image", "import Solver.Isa.X86"),
                ("Isa/X86", "import X86.Semantics"),
                ("Isa/Arm", "import Arm.Exec"),
                ("Core/State", "import Solver.Llvm2.Memory"),
                ("Llvm/Effect", "import Solver.Isa2.Jit.Elf"),
                ("Llvm/Effect", "import Solver.Llvm.Symbolic")):
            self.assertFalse(list(check(module, code)), f"{module}: {code}")

    def test_no_endtoend_import_allowlist(self):
        check = check_generic_only.check_layer
        edge = "import Solver.EndToEnd.ReadOnly"
        self.assertTrue(list(check("CallGraph/ReadOnly", edge)))
        self.assertTrue(list(check("Llvm/ReducedProduct", "import Solver.EndToEnd.SSA")))
        self.assertTrue(list(check("CallGraph/Linked", "import Solver.EndToEnd.LinkedPointer")))
        self.assertFalse(list(check("CallGraph/ReadOnly", "import Solver.Flow.ReadOnly")))


class LeanCodeLinesTest(unittest.TestCase):
    def test_nested_block_comment_keeps_depth(self):
        self.assertEqual(
            flagged(["/- outer", "/- inner", "-/", "def x := sorry", "-/"]), [])
        self.assertEqual(
            flagged(["/- outer", "/- inner", "-/", "def ok := 1", "-/",
                     "def x := sorry"]), [6])

    def test_delimiter_in_string_does_not_open_comment(self):
        self.assertEqual(flagged(['def s := "/-"', "def x := sorry"]), [2])
        self.assertEqual(flagged(['def s := "--"', "def x := sorry"]), [2])
        self.assertEqual(flagged([r'def s := "a\" /-"', "def x := sorry"]), [2])

    def test_delimiter_in_string_does_not_close_comment(self):
        # Inside a block comment, `-/` still closes it (Lean has no string
        # awareness in comments), so the following line is real code.
        self.assertEqual(
            flagged(["/- comment", 'def s := "-/"', "def x := sorry", "-/"]), [3])

    def test_line_comment_delimiters_are_ignored(self):
        self.assertEqual(flagged(["-- note /-", "def x := sorry"]), [2])
        self.assertEqual(flagged(["-- sorry here", "def ok := 1"]), [])

    def test_open_and_close_on_one_line(self):
        self.assertEqual(flagged(["/- doc -/ def ok := 1", "def x := sorry"]), [2])
        self.assertEqual(flagged(["/- doc -/ def x := sorry"]), [1])
        self.assertEqual(flagged(["/- sorry -/", "def ok := 1"]), [])

    def test_char_literal_does_not_open_string(self):
        self.assertEqual(flagged(["def c := '\"'", "def x := sorry"]), [2])
        self.assertEqual(flagged(["def c := '\\''", "def x := sorry"]), [2])
        self.assertEqual(flagged(["def c := '\\\\'", "def x := sorry"]), [2])
        self.assertEqual(flagged([r"def c := '\u0022'", "def x := sorry"]), [2])
        self.assertEqual(flagged([r"def c := '\x22'", "def x := sorry"]), [2])
        self.assertEqual(flagged(["def c := 'a'", "def x := sorry"]), [2])
        # A forbidden construct after a char literal on the same line is code.
        self.assertEqual(flagged(["def c := '\"'; def x := sorry"]), [1])
        self.assertEqual(flagged(["def c := 'a' -- sorry", "def ok := 1"]), [])

    def test_prime_identifier_does_not_swallow_rest_of_line(self):
        # `h'` ends an identifier; the following `--`, string, and block
        # comment delimiters must still take effect.
        self.assertEqual(flagged(["have h' := x -- sorry"]), [])
        self.assertEqual(flagged(["have h' := x -- sorry", "def x := sorry"]), [2])
        self.assertEqual(flagged(['have h\' := "sorry"']), [])
        self.assertEqual(flagged(['have h\' := "sorry"', "def x := sorry"]), [2])
        self.assertEqual(flagged(["have h' := /- sorry -/ 1"]), [])
        self.assertEqual(flagged(["have h' := /- outer /- inner -/ -/ def x := sorry"]), [1])
        self.assertEqual(
            flagged(["have h' := /- outer", "/- inner", "-/", "def ok := 1",
                     "-/", "def x := sorry"]), [6])
        self.assertEqual(flagged(["let x' := 1 -- sorry"]), [])

    def test_forbidden_words_in_strings_and_comments_are_not_code(self):
        self.assertEqual(flagged(['def s := "sorry"', "def ok := 1"]), [])
        self.assertEqual(flagged(["partial def f := 1"]), [1])

    def test_axiom_and_opaque_after_declaration_modifiers(self):
        # A declaration keyword following Lean modifiers (`private`,
        # `protected`, `noncomputable`, ...) is still a declaration.
        self.assertEqual(flagged(["axiom f : True"]), [1])
        self.assertEqual(flagged(["opaque f : Nat := 0"]), [1])
        self.assertEqual(flagged(["private axiom f : True"]), [1])
        self.assertEqual(flagged(["private opaque f : Nat := 0"]), [1])
        self.assertEqual(flagged(["protected axiom f : True"]), [1])
        self.assertEqual(flagged(["noncomputable opaque f : Nat := 0"]), [1])
        self.assertEqual(flagged(["private noncomputable opaque f : Nat := 0"]), [1])
        self.assertEqual(flagged(["  private axiom f : True"]), [1])

    def test_axiom_and_opaque_after_attribute_lists(self):
        # Attribute lists may precede the keyword, follow a modifier, or
        # span lines; the keyword is reported at its physical line.
        self.assertEqual(flagged(['@[simp] axiom fixture (n : Nat) : n + 0 = n']), [1])
        self.assertEqual(flagged(['@[inline] opaque fixture : Nat := 0']), [1])
        self.assertEqual(flagged(['@[simp] private axiom fixture : True']), [1])
        self.assertEqual(flagged(['@[simp] private opaque fixture : Nat := 0']), [1])
        self.assertEqual(flagged(['@[simp, inline] opaque fixture : Nat := 0']), [1])
        self.assertEqual(flagged(['private @[simp] axiom fixture : True']), [1])
        self.assertEqual(flagged(['  @[simp] axiom fixture : True']), [1])
        self.assertEqual(flagged(['@[simp]', 'axiom fixture : True']), [2])
        self.assertEqual(flagged(['@[simp]', '  axiom fixture : True']), [2])
        self.assertEqual(flagged(['@[' , '  simp', ']', 'axiom fixture : True']), [4])
        self.assertEqual(flagged(['@[simp]', 'private axiom fixture : True']), [2])
        self.assertEqual(flagged(['@[simp]', 'def ok := 1', 'axiom fixture : True']), [3])
        # Attributes on other declarations are not declarations of these kinds.
        self.assertEqual(flagged(['@[simp] def fixture : Nat := 0']), [])
        self.assertEqual(flagged(['@[simp]', 'def fixture : Nat := 0']), [])

    def test_axiom_and_opaque_keyword_must_be_the_declaration(self):
        # Only the declaration keyword itself counts: longer identifiers,
        # uses in term position, and a bare `axiom` inside an attribute
        # list are not declarations.
        self.assertEqual(flagged(['def axiomX : Nat := 0']), [])
        self.assertEqual(flagged(['def myaxiom : Nat := 0']), [])
        self.assertEqual(flagged(['def opaqueX : Nat := 0']), [])
        self.assertEqual(flagged(['def f := axiom']), [])
        self.assertEqual(flagged(['def axiom : Nat := 0']), [])

    def test_axiom_and_opaque_after_attribute_lists_in_comments_and_strings(self):
        self.assertEqual(flagged(['-- @[simp] axiom fixture : True']), [])
        self.assertEqual(flagged(['/- @[simp] opaque fixture : Nat := 0 -/']), [])
        self.assertEqual(flagged(['def s := "@[simp] axiom fixture : True"']), [])
        # A genuine declaration after the comment/string line is reported
        # at its own line number.
        self.assertEqual(flagged(['-- @[simp] axiom fixture : True',
                                  '@[simp] axiom fixture : True']), [2])
        self.assertEqual(flagged(['def s := "@[simp] opaque fixture : Nat := 0"',
                                  '@[inline] opaque fixture : Nat := 0']), [2])

    def test_extern_attribute_at_line_start_and_indented(self):
        # `@` has no word boundary before it at line start or after
        # indentation, so the attribute needs its own token boundary.
        self.assertEqual(flagged(['@[extern "fixture"] def fixture : Nat := 0']), [1])
        self.assertEqual(flagged(['  @[extern "fixture"] def fixture : Nat := 0']), [1])
        self.assertEqual(flagged(['@[extern] def fixture : Nat := 0']), [1])
        # A genuine attribute on a later line reports its own line number.
        self.assertEqual(flagged(["def ok := 1", '@[extern "fixture"] def fixture : Nat := 0']), [2])

    def test_extern_attribute_in_comments_and_strings_is_not_code(self):
        self.assertEqual(flagged(['-- @[extern "fixture"] def fixture : Nat := 0']), [])
        self.assertEqual(flagged(['/- @[extern "fixture"] def fixture : Nat := 0 -/']), [])
        self.assertEqual(flagged(['def s := "@[extern \\"fixture\\"]"']), [])
        # Longer attribute names are not the extern attribute.
        self.assertEqual(flagged(['@[external "fixture"] def fixture : Nat := 0']), [])
        self.assertEqual(flagged(['@[externFoo "fixture"] def fixture : Nat := 0']), [])

    def test_axiom_and_opaque_in_comments_and_strings_are_not_code(self):
        self.assertEqual(flagged(["-- private axiom f : True"]), [])
        self.assertEqual(flagged(["/- private opaque f : Nat := 0 -/"]), [])
        self.assertEqual(flagged(['def s := "private axiom f : True"']), [])
        self.assertEqual(flagged(['def s := "private opaque f : Nat := 0"']), [])
        # Genuine declarations on later lines are still reported, at their
        # own line numbers.
        self.assertEqual(flagged(["-- private axiom f : True",
                                  "private axiom g : True"]), [2])
        self.assertEqual(flagged(['def s := "opaque"', "private opaque g : Nat := 0"]), [2])


class KeepStringsTest(unittest.TestCase):
    """The kernel-hardcoding scan keeps string contents: a target-specific
    name inside a string literal is still a reference in the source."""

    HARDCODE = re.compile(
        r'\b(task_struct|mm_struct|vmlinux|printk)\b', re.IGNORECASE)

    def hardcode(self, lines):
        return [lineno for lineno, code in
                check_generic_only.lean_code_lines(lines, keep_strings=True)
                if self.HARDCODE.search(code)]

    def test_name_in_string_is_flagged(self):
        self.assertEqual(self.hardcode(['def s := "task_struct"']), [1])
        self.assertEqual(self.hardcode([r'def s := "a\" vmlinux"']), [1])

    def test_name_in_comment_is_not_flagged(self):
        self.assertEqual(self.hardcode(['-- task_struct', 'def s := "ok"']), [])
        self.assertEqual(self.hardcode(['/- mm_struct -/', 'def ok := 1']), [])
        self.assertEqual(
            self.hardcode(['/- outer', '/- inner', '-/', 'def ok := 1', '-/']), [])

    def test_delimiter_in_string_does_not_open_comment(self):
        self.assertEqual(self.hardcode(['def s := "/-"', 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode(['def s := "--"', 'def x := "printk"']), [2])

    def test_char_literal_does_not_open_string(self):
        self.assertEqual(self.hardcode(["def c := '\"'", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode(["def c := '\\''", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode(["def c := '\\\\'", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode([r"def c := '\u0022'", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode([r"def c := '\x22'", 'def x := "vmlinux"']), [2])
        self.assertEqual(self.hardcode(["def c := 'a'", 'def x := "vmlinux"']), [2])

    def test_prime_identifier_keeps_string_and_comment_state(self):
        self.assertEqual(self.hardcode(["let x' := \"vmlinux\""]), [1])
        self.assertEqual(self.hardcode(["have h' := x -- vmlinux"]), [])
        self.assertEqual(self.hardcode(["have h' := \"vmlinux\""]), [1])
        self.assertEqual(self.hardcode(["have h' := /- vmlinux -/ 1"]), [])


class EdslClosureTest(unittest.TestCase):
    """Issue #1301: the proof-policy scan covers the pinned EDSL import
    closure, not just repository source."""

    def fixture(self, modules, pin="abc123", extra=None):
        import json
        import tempfile
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "solver").mkdir()
        (root / "solver" / "Entry.lean").write_text(
            "import EDSL.Top\n", encoding="utf-8")
        (root / "lake-manifest.json").write_text(json.dumps({
            "packagesDir": "packages",
            "packages": [{"name": "edsl", "rev": pin}],
        }), encoding="utf-8")
        for rel, text in modules.items():
            target = root / "packages" / "edsl" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text, encoding="utf-8")
        for rel, text in (extra or {}).items():
            target = root / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text, encoding="utf-8")
        return root

    def check(self, root):
        import unittest.mock
        with unittest.mock.patch.object(
                check_generic_only, "_git_head", return_value=None):
            return check_generic_only.edsl_closure_errors(root)

    def test_transitively_imported_sorry_fails(self):
        root = self.fixture({
            "EDSL/Top.lean": "import EDSL.Leaf\n",
            "EDSL/Leaf.lean": "theorem unused : True := by\n  sorry\n",
        })
        errors = self.check(root)
        self.assertEqual(len(errors), 1)
        self.assertIn("EDSL/Leaf.lean:2", errors[0])

    def test_axiom_and_partial_def_in_closure_fail(self):
        root = self.fixture({
            "EDSL/Top.lean": "import EDSL.Leaf\n",
            "EDSL/Leaf.lean": "private axiom f : True\npartial def g : Nat := 0\n",
        })
        errors = self.check(root)
        self.assertEqual(len(errors), 2)
        self.assertTrue(any("EDSL/Leaf.lean:1" in e for e in errors))
        self.assertTrue(any("EDSL/Leaf.lean:2" in e for e in errors))

    def test_comment_and_unimported_fixture_pass(self):
        root = self.fixture({
            "EDSL/Top.lean": "import EDSL.Leaf\n",
            "EDSL/Leaf.lean": "/- sorry axiom f -/\n-- native_decide\ntheorem ok : True := trivial\n",
            "EDSL/CleanedUp.lean": "theorem leaf : True := by\n  sorry\n",
        }, extra={"tests/Fixture.lean": "theorem t : True := by\n  sorry\n",
                  "EDSL/UnusedTest.lean": "theorem t : True := by\n  sorry\n"})
        self.assertEqual(self.check(root), [])

    def test_missing_imported_source_fails(self):
        root = self.fixture({
            "EDSL/Top.lean": "import EDSL.Gone\n",
        })
        errors = self.check(root)
        self.assertEqual(len(errors), 1)
        self.assertIn("EDSL.Gone", errors[0])
        self.assertIn("EDSL/Gone.lean", errors[0])

    def test_pin_mismatch_fails(self):
        import unittest.mock
        root = self.fixture({
            "EDSL/Top.lean": "theorem ok : True := trivial\n",
        })
        with unittest.mock.patch.object(
                check_generic_only, "_git_head", return_value="other"):
            errors = check_generic_only.edsl_closure_errors(root)
        self.assertEqual(len(errors), 1)
        self.assertIn("pin mismatch", errors[0])

    def test_missing_manifest_package_fails(self):
        import json
        import tempfile
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "lake-manifest.json").write_text(
            json.dumps({"packagesDir": "packages", "packages": []}),
            encoding="utf-8")
        errors = check_generic_only.edsl_closure_errors(root)
        self.assertEqual(len(errors), 1)
        self.assertIn("no edsl package pin", errors[0])

    def test_repository_closure_is_clean(self):
        self.assertEqual(check_generic_only.edsl_closure_errors(ROOT), [])


if __name__ == "__main__":
    unittest.main()
