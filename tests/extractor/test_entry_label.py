"""Replay starts at a function's first block, whatever LLVM calls it."""

from io import StringIO
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K

# A later block is called `entry`; taken and untaken branches differ.
LATER = """define i32 @later(i1 %c) {
start:
  br i1 %c, label %entry, label %other
entry:
  ret i32 7
other:
  ret i32 9
}
"""

# The first block is a phi predecessor and no block is called `entry`.
NAMED = """define i32 @named(i1 %c) {
start:
  br i1 %c, label %yes, label %join
yes:
  br label %join
join:
  %r = phi i32 [ 7, %yes ], [ 9, %start ]
  ret i32 %r
}
"""

# An unlabelled first block beside a later `entry`, reached by a switch and
# named as a phi predecessor. `entry.1` is already taken.
UNLABELLED = """define i32 @unlabelled(i1 %c) {
  switch i1 %c, label %entry.1 [
    i1 true, label %entry
  ]
entry:
  br label %join
entry.1:
  br label %join
join:
  %r = phi i32 [ 7, %entry ], [ 9, %entry.1 ]
  ret i32 %r
}
"""

# A terminator ends its block, so the second return starts the implicit `%0`.
IMPLICIT = """define i32 @implicit(i1 %c) {
entry:
  br i1 %c, label %left, label %0
left:
  ret i32 7
  ret i32 9
}
"""

# The unnamed argument, first block and unwritten result take `%0` to `%2`.
# The implicit blocks after the branch are `%4`, `%5` and `%6`, and the phi
# names the first two. The branch is broken after a comma.
NUMBERED = """define i32 @numbered(i1 %0) {
  add i32 3, 4
  %3 = add i32 7, 0
  br i1 %0, label %4,
    label %5
  br label %6
  br label %6
  %7 = phi i32 [ %3, %4 ], [ 9, %5 ]
  ret i32 %7
}
"""

FIXTURES = {"later": LATER, "named": NAMED, "unlabelled": UNLABELLED,
            "implicit": IMPLICIT, "numbered": NUMBERED}

# Replay does not model `indirectbr`; the next block's return must not replace it.
JUMP = """define i32 @jump(ptr %p) {
  indirectbr ptr %p, [label %1]
  ret i32 7
}
"""

# Calls without a written name take a number only when they return a value.
CALLS = """declare i32 @g()
declare void @h(ptr)
define void @calls(ptr %0) personality ptr null {
  call void @h(ptr %0)
  tail call noundef i32 @g()
  fence seq_cst
  store i32 0, ptr %0
  load i32, ptr %0
  invoke i32 @g()
    to label %5
    unwind label %6
  ret void
  landingpad { ptr, i32 }
    cleanup
  ret void
}
"""


# `cleanup`, `catch` and `filter` continue their landingpad: they take no
# local slot of their own, so the implicit block after the landingpad is
# `%4` (after the landingpad result `%3`), not `%5` or `%7`.
LANDINGPAD = """declare i32 @g()
declare i32 @personality(...)
@TI = external constant i32
define i32 @lpad(i32 %x) personality ptr @personality {
  %r = invoke i32 @g() to label %1 unwind label %2
1:
  ret i32 %r
2:
  %3 = landingpad { ptr, i32 }
        cleanup
        catch ptr @TI
        filter [1 x i32] zeroinitializer
  ret i32 0
  br label %5
5:
  ret i32 %x
}
"""

# Both destinations of `invoke` sit on later lines after a comment; the
# following block belongs to the invoke's block. A split destination must not
# become a separate `extram` instruction in the predecessor.
SPLIT_INVOKE = """declare i32 @g()
declare i32 @personality(...)
define i32 @split(i32 %x) personality ptr @personality {
entry:
  %r = invoke i32 @g() to label ; continuation
          %ok
          unwind label ; handler
          %err
ok:
  ret i32 %r
err:
  %lp = landingpad { ptr, i32 } cleanup
  ret i32 0
}
"""

# Omitted fixed formals are unnamed SSA values numbered before local results.
ANONYMOUS = """define i32 @anon(i32, i32) {
entry:
  %2 = sub i32 %0, %1
  ret i32 %2
}
"""

# The same function with the implicit parameter slots spelled out.
EXPLICIT = """define i32 @anon(i32 %0, i32 %1) {
entry:
  %2 = sub i32 %0, %1
  ret i32 %2
}
"""

# Named and unnamed formals share one positional numbering sequence; the
# variadic marker takes no slot.
MIXED = """define i32 @mixed(ptr %p, i32, i64 %b, i32, ...) {
entry:
  %2 = sub i32 %0, %1
  ret i32 %2
}
"""

# Instructions share a line with their labels, with and without a space. The
# last block label needs quoting and contains a colon.
COMPACT = """define i32 @compact(ptr %p) {
start: store i32 1, ptr %p
  br label %next
next:; a comment only
  br label %"a:b"
"a:b":switch i32 0, label %done [
  ]
done:ret i32 7
}
"""


def parse(text):
    fn, = K.parse_ll(text)
    return fn


class EntryLabelTest(unittest.TestCase):
    def test_first_block_takes_the_entry_label(self):
        for name, text in FIXTURES.items():
            labels = [label for label, _ in parse(text)["blocks"]]
            self.assertEqual(labels[0], "entry", name)
            self.assertEqual(len(labels), len(set(labels)), name)
        self.assertEqual([l for l, _ in parse(UNLABELLED)["blocks"]],
                         ["entry", "entry.2", "entry.1", "join"])

    def test_omitted_formals_take_numbered_slots(self):
        anon, explicit = parse(ANONYMOUS), parse(EXPLICIT)
        self.assertEqual((anon["ptypes"], anon["pnames"]), (["i32", "i32"], ["%0", "%1"]))
        self.assertEqual(anon["pnames"], explicit["pnames"])
        self.assertIsNone(anon["entry_slot"])
        self.assertEqual(K.canon_fn(anon), K.canon_fn(explicit))
        self.assertIn('(Val.reg "0") (Val.reg "1")', K.emit_block(anon["blocks"][0], anon))

    def test_named_and_unnamed_formals_share_slot_order(self):
        fn = parse(MIXED)
        self.assertEqual(fn["pnames"], ["%p", "%0", "%b", "%1", ""])
        self.assertEqual(fn["ptypes"], ["ptr", "i32", "i64", "i32", "."])
        self.assertIsNone(fn["entry_slot"])
        emitted = StringIO()
        K.emit_lean_fn(emitted, fn)
        self.assertIn('params := [("p", Ty.ptr), ("0", (Ty.i 32)), '
                      '("b", (Ty.i 64)), ("1", (Ty.i 32)), ("", Ty.ptr)]',
                      emitted.getvalue())
        out = StringIO()
        out.write("import Solver.Llvm.Effect\nopen Klean.Llvm\n")
        out.write(emitted.getvalue().partition("\ndef asmSites_")[0] + "\n")
        out.write("#guard runEntry fn_mixed 8 [0, 9, 0, 2, 0] == some 7\n")
        out.write("#guard (Effect.runLocal fn_mixed 8 "
                  "(entryState fn_mixed [0, 9, 0, 2, 0] { mem := Mem.empty }))"
                  ".bind Scalar.concrete == some 7\n")
        with tempfile.TemporaryDirectory() as work:
            source = Path(work) / "Mixed.lean"
            source.write_text(out.getvalue())
            run = subprocess.run(["lake", "env", "lean", "-j1", str(source)], cwd=ROOT,
                                 capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def test_implicit_blocks_take_llvm_numbers(self):
        for text, labels in ((IMPLICIT, ["entry", "left", "0"]),
                             (NUMBERED, ["entry", "4", "5", "6"]),
                             (JUMP, ["entry", "1"]),
                             (CALLS, ["entry", "5", "6"]),
                             (LANDINGPAD, ["entry", "1", "2", "4", "5"])):
            self.assertEqual([label for label, _ in parse(text)["blocks"]], labels)

    def test_landingpad_clauses_stay_with_their_landingpad(self):
        fn = parse(LANDINGPAD)
        labels = [label for label, _ in fn["blocks"]]
        self.assertEqual(len(labels), len(set(labels)))
        pad = fn["blocks"][2][1]
        self.assertEqual([i["op"] for i in pad], ["landingpad", "ret"])
        self.assertEqual(pad[0]["raw"],
                         "landingpad { ptr, i32 } cleanup catch ptr @TI "
                         "filter [1 x i32] zeroinitializer")

    def test_split_invoke_destinations_bind_to_the_invoke(self):
        fn = parse(SPLIT_INVOKE)
        self.assertEqual([label for label, _ in fn["blocks"]],
                         ["entry", "ok", "err"])
        invoke, = fn["blocks"][0][1]
        self.assertEqual(invoke["op"], "invoke")
        self.assertEqual(invoke["callee"], "g")
        self.assertEqual([i["op"] for i in fn["blocks"][1][1]], ["ret"])
        self.assertEqual(fn["blocks"][2][1][0]["op"], "landingpad")

    def test_instructions_after_labels_are_kept(self):
        split = COMPACT
        for label in ("start:", "next:", '"a:b":', "done:"):
            split = split.replace("\n" + label, "\n" + label + "\n ")
        fn = parse(COMPACT)
        self.assertEqual(fn["blocks"], parse(split)["blocks"])
        self.assertEqual([[i["op"] for i in body] for _, body in fn["blocks"]],
                         [["store", "br"], ["br"], ["switch"], ["ret"]])

    @unittest.skipUnless(shutil.which("llvm-as"), "llvm-as not installed")
    def test_fixtures_are_valid_llvm(self):
        for name, text in dict(FIXTURES, jump=JUMP, calls=CALLS,
                               compact=COMPACT, landingpad=LANDINGPAD,
                               split=SPLIT_INVOKE).items():
            run = subprocess.run(["llvm-as", "-o", "/dev/null"], input=text,
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, f"{name}: {run.stderr}")

    def test_scalar_and_effect_replay(self):
        out = StringIO()
        out.write("import Solver.Llvm.Effect\nopen Klean.Llvm\n")
        for name, text in FIXTURES.items():
            fn = StringIO()
            K.emit_lean_fn(fn, parse(text))
            out.write(fn.getvalue().partition("\ndef asmSites_")[0] + "\n")
            for arg, result in ((1, 7), (0, 9)):
                out.write(f"#guard runEntry fn_{name} 8 [{arg}] == some {result}\n"
                          f"#guard (Effect.runLocal fn_{name} 8 "
                          f"(entryState fn_{name} [{arg}] {{ mem := Mem.empty }}))"
                          f".bind Scalar.concrete == some {result}\n")
        fn = StringIO()
        K.emit_lean_fn(fn, parse(JUMP))
        out.write(fn.getvalue().partition("\ndef asmSites_")[0] + "\n")
        out.write("#guard (runEntry fn_jump 8 [1]).isNone\n"
                  "#guard ((Effect.runLocal fn_jump 8 "
                  "(entryState fn_jump [1] { mem := Mem.empty }))"
                  ".bind Scalar.concrete).isNone\n")
        # No block, and a taken edge with no block, still give no result.
        out.write('def empty : Fn := { name := "e", params := [], ret := .i 32, blocks := [] }\n'
                  "#guard (runEntry empty 8 []).isNone\n"
                  "#guard (Effect.enter empty [] { mem := Mem.empty }).isNone\n"
                  'def dangling : Fn := { empty with blocks := '
                  '[{ label := "entry", body := [], term := .br "gone" }] }\n'
                  "#guard (runEntry dangling 8 []).isNone\n")
        with tempfile.TemporaryDirectory() as work:
            source = Path(work) / "Entry.lean"
            source.write_text(out.getvalue())
            run = subprocess.run(["lake", "env", "lean", "-j1", str(source)], cwd=ROOT,
                                 capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
