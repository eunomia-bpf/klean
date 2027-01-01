"""One register index inside a constant field path."""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


TYPES = """
target datalayout = "e-p:64:64-i64:64"
%entry = type { i32, i64, i32 }
%table = type { i64, [4 x %entry] }
%grid = type { i32, [3 x [5 x i16]] }
%tail = type { i32, i32, [0 x i64] }
"""


def emit(gep, layout=None, params="ptr %p, i64 %i, i32 %j"):
    types = TYPES if layout is None else TYPES.replace("e-p:64:64-i64:64", layout)
    fn, = K.parse_ll(f"{types}define void @run({params}) {{\nentry:\n  %v = {gep}\n  ret void\n}}\n")
    return K.emit_insn(fn["blocks"][0][1][0])


def split(line):
    """The `(stride, offset)` of an emitted two-index form, else None."""
    if m := re.search(r"Instr\.gep \(Ty\.arr (\d+) \(Ty\.i 8\)\).*Val\.int 64 (\d+) \}\]", line):
        return int(m[1]), int(m[2])
    return None


def returned_path(fn):
    """Recover (stride, offset) for a straight-line pointer and index probe."""
    base, index = fn["pnames"]
    (_, body), = fn["blocks"]
    pointers = {base: (0, 0)}
    scales = {index: 1}
    for ins in body:
        if ins["op"] == "ret":
            return pointers[ins["v"]]
        # Clang can scale the index explicitly before a byte GEP.
        if ins["op"] == "mul" and ins["ty"] == "i64":
            scales[ins["result"]] = scales[ins["lhs"]] * int(ins["rhs"])
            continue
        if ins["op"] != "gep" or "Instr.gep " not in K.emit_insn(ins):
            raise ValueError(f"unexpected address instruction: {ins}")
        stride, offset = pointers[ins["base"]]
        if "indexed" in ins:
            scale, extra = ins["indexed"]
            offset += extra
            (idx,) = [v for _, v in ins["steps"] if v.startswith("%")]
        else:
            # A constant byte step can precede or follow the scaled step.
            ((_, idx),) = ins["steps"]
            scale = ins.get("stride_bytes") or {"i8": 1, "i64": 8}[ins["elem"]]
        if idx.startswith("%"):
            stride += scale * scales[idx]
        else:
            offset += scale * int(idx)
        pointers[ins["result"]] = stride, offset
    raise ValueError("missing pointer return")


class IndexedGep(unittest.TestCase):
    def test_paths(self):
        cases = {
            # Array member: table->slot[i] and table->slot[i].count.
            "getelementptr %table, ptr %p, i64 0, i32 1, i64 %i": (24, 8),
            "getelementptr %table, ptr %p, i64 0, i32 1, i64 %i, i32 2": (24, 24),
            # Record selected first, then a constant path: table[i].slot[2].
            "getelementptr %table, ptr %p, i64 %i, i32 1, i64 2": (104, 56),
            # Constants on both sides of the register index.
            "getelementptr %table, ptr %p, i64 1, i32 1, i64 %i, i32 1": (24, 120),
            "getelementptr %grid, ptr %p, i64 0, i32 1, i64 %i, i64 3": (10, 10),
            "getelementptr %grid, ptr %p, i64 0, i32 1, i64 2, i64 %i": (2, 24),
            # A flexible array member has no bound on its index.
            "getelementptr %tail, ptr %p, i64 0, i32 2, i64 %i": (8, 8),
        }
        for gep, expected in cases.items():
            with self.subTest(gep=gep):
                self.assertEqual(split(emit(gep)), expected)

    def test_emitted_form(self):
        self.assertEqual(
            emit("getelementptr %table, ptr %p, i64 0, i32 1, i32 %j").strip(),
            '{ result := some "v", body := Instr.gep (Ty.arr 24 (Ty.i 8)) (Val.reg "p") '
            '[{ ty := (Ty.i 32), value := (Val.reg "j") }, { ty := Ty.i 64, value := Val.int 64 8 }] }')

    def test_unsupported(self):
        cases = (
            # Two register indices.
            "getelementptr %table, ptr %p, i64 %i, i32 1, i64 %i",
            "getelementptr %grid, ptr %p, i64 0, i32 1, i64 %i, i64 %i",
            # Struct members take constants.
            "getelementptr %table, ptr %p, i64 0, i32 %j",
            # Constants outside their array or record, or negative.
            "getelementptr %table, ptr %p, i64 %i, i32 1, i64 4",
            "getelementptr %table, ptr %p, i64 %i, i32 2",
            "getelementptr %table, ptr %p, i64 -1, i32 1, i64 %i",
            # Unknown element type.
            "getelementptr %opaque, ptr %p, i64 0, i32 1, i64 %i",
            # A constant expression is not a register.
            "getelementptr %table, ptr %p, i64 0, i32 1, i64 ptrtoint (ptr @g to i64)",
        )
        for gep in cases:
            with self.subTest(gep=gep):
                self.assertIn("Instr.extram", emit(gep))
        path = "getelementptr %table, ptr %p, i64 0, i32 1, i64 %i"
        for layout in ("e-p:32:32", "e-p:64:64:64:32", "e-p:64:64-ni:0"):
            with self.subTest(layout=layout):
                self.assertIn("Instr.extram", emit(path, layout))
        self.assertIn("Instr.extram", emit(path.replace(", ptr %p,", ", ptr addrspace(1) %p,")))

    def test_split_offsets(self):
        # Exercise both split forms independently of the installed compiler.
        paths = (
            ("%n = mul nsw i64 %i, 24\n  %a = getelementptr i8, ptr %p, i64 16\n"
             "  %r = getelementptr i8, ptr %a, i64 %n"),
            ("%a = getelementptr %entry, ptr %p, i64 %i\n"
             "  %r = getelementptr i8, ptr %a, i64 16"),
        )
        for path in paths:
            with self.subTest(path=path):
                fn, = K.parse_ll(f"""{TYPES}
define ptr @run(ptr %p, i64 %i) {{
entry:
  {path}
  %unused = getelementptr i8, ptr %p, i64 42
  ret ptr %r
}}
""")
                self.assertEqual(returned_path(fn), (24, 16))

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_clang_offsets(self):
        c = """
        struct entry { unsigned key; unsigned long value; unsigned count; };
        struct table { unsigned long lock; struct entry slot[16]; };
        struct tail { unsigned len, cap; unsigned long data[]; };
        unsigned long *value(struct table *t, long i) { return &t->slot[i].value; }
        struct entry *record(struct table *t, long i) { return &t[i].slot[3]; }
        unsigned long *item(struct tail *t, long i) { return &t->data[i]; }
        _Static_assert(sizeof(struct entry) == 24 && sizeof(struct table) == 392, "size");
        _Static_assert(__builtin_offsetof(struct table, slot[0].value) == 16, "value");
        _Static_assert(__builtin_offsetof(struct table, slot[3]) == 80, "slot");
        _Static_assert(__builtin_offsetof(struct tail, data) == 8, "data");
        """
        ir = subprocess.check_output(
            ["clang", "--target=x86_64-linux-gnu", "-O2", "-fstrict-flex-arrays=3",
             "-S", "-emit-llvm", "-x", "c", "-", "-o", "-"], text=True, input=c)
        found = {fn["name"]: returned_path(fn) for fn in K.parse_ll(ir)}
        self.assertEqual(found, dict(value=(24, 16), record=(392, 80), item=(8, 8)))


if __name__ == "__main__":
    unittest.main()
