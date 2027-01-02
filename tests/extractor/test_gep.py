"""Member recovery on LLVM IR with and without optimization."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import extract as K


TYPES = """
%struct.record = type { i64, %struct.inner }
%struct.inner = type { i8, i32 }
"""
DEBUG = """
!1 = !DILocalVariable(name: "p", type: !2)
!2 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !3, size: 64)
!3 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !4)
!4 = !DIDerivedType(tag: DW_TAG_typedef, name: "record_t", baseType: !5)
!5 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "record", size: 128, elements: !6)
!6 = !{!7, !8}
!7 = !DIDerivedType(tag: DW_TAG_member, name: "tag", scope: !5, size: 64)
!8 = !DIDerivedType(tag: DW_TAG_member, name: "pair", scope: !5, baseType: !9, size: 64, offset: 64)
!9 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "inner", size: 64, elements: !10)
!10 = !{!11, !12}
!11 = !DIDerivedType(tag: DW_TAG_member, name: "c", scope: !9, size: 8)
!12 = !DIDerivedType(tag: DW_TAG_member, name: "value", scope: !9, size: 32, offset: 32)
!13 = !DILocalVariable(name: "r", type: !4)
"""
BIND = "#dbg_value(ptr %p, !1, !DIExpression(), !20)"
BYTE = "%v = getelementptr inbounds i8, ptr %p, i64 12"
TYPED = "%v = getelementptr %struct.record, ptr %p, i64 0, i32 1, i32 1"
ASSIGN = "#dbg_assign(i1 undef, !13, !DIExpression(), !25, ptr %p, !DIExpression(), !20)"
ARRAY = DEBUG.replace("size: 128", "size: 448").replace(
    'name: "pair", scope: !5, baseType: !9, size: 64',
    'name: "table", scope: !5, baseType: !14, size: 384') + """
!14 = !DICompositeType(tag: DW_TAG_array_type, baseType: !9, size: 384, elements: !15)
!15 = !{!16, !17}
!16 = !DISubrange(count: 2)
!17 = !DISubrange(count: 3, lowerBound: 0)
"""
LINK_FIELD = ('name: "pair", scope: !5, baseType: !9', 'name: "next", scope: !5, baseType: !2')
LINK = DEBUG.replace(*LINK_FIELD)
FOLLOW = """%addr = getelementptr inbounds i8, ptr %p, i64 8
  %next = load ptr, ptr %addr, align 8
  %v = getelementptr inbounds i8, ptr %next, i64 8"""
FRAMES = DEBUG.replace('name: "p",', 'name: "p", scope: !30,') + """
!14 = !DILocalVariable(name: "q", scope: !31, type: !15)
!15 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !9, size: 64)
!20 = !DILocation(line: 0, scope: !30)
!21 = !DILocation(line: 0, scope: !31, inlinedAt: !22)
!22 = distinct !DILocation(line: 4, scope: !30)
!23 = !DILocation(line: 3, scope: !32, inlinedAt: !22)
!24 = distinct !DILocation(line: 5, scope: !30)
!30 = distinct !DISubprogram(name: "get")
!31 = distinct !DISubprogram(name: "read")
!32 = !DILexicalBlockFile(scope: !33, file: !40, discriminator: 1)
!33 = distinct !DILexicalBlock(scope: !31, line: 3)
"""
INLINE = "#dbg_value(ptr %p, !14, !DIExpression(), !21)"
INNER = BYTE.replace("12", "4") + ", !dbg !23"


def module(gep=BYTE, binding=BIND, debug=DEBUG, types=TYPES):
    return f"""{types}
define ptr @get(ptr %p) {{
  {binding}
  {gep}
  ret ptr %v
}}
{debug}"""


def geps(ir):
    return [ins for fn in K.parse_ll(ir) for _, block in fn["blocks"]
            for ins in block if ins["op"] == "gep"]


class GepFields(unittest.TestCase):
    def test_frame_local_types(self):
        code = INNER.replace("%v", "%x") + "\n  " + BYTE + ", !dbg !24"
        legacy = ("tail call void @llvm.dbg.value(metadata ptr %p, metadata !14, "
                  "metadata !DIExpression()), !dbg !21")
        storage = "#dbg_declare(ptr %p, !13, !DIExpression(), !20)"
        debug = FRAMES.replace('name: "r",', 'name: "r", scope: !30,')
        for records in ((BIND, INLINE), (INLINE, BIND), (BIND, legacy),
                        (storage, INLINE), (ASSIGN, INLINE)):
            with self.subTest(records=records):
                inner, outer = geps(module(code, "\n  ".join(records), debug))
                self.assertEqual(inner["field"], dict(struct="inner", path=["value"],
                                                      offset_bits=32, via="dbg_frame"))
                self.assertEqual(outer["field"], dict(struct="record", path=["pair", "value"],
                                                      offset_bits=96, via="dbg_frame"))

    def test_frame_requires_unambiguous_visible_binding(self):
        bindings = BIND + "\n  " + INLINE
        ir = module(INNER, bindings, FRAMES)
        for invalid in (
                ir.replace(", !dbg !23", ""),
                ir.replace(", !dbg !23", " ; comment, !dbg !23"),
                ir.replace("line: 4, scope: !30)", "line: 4, scope: !30, inlinedAt: !22)"),
                ir.replace("line: 4, scope: !30)", "line: 4, scope: !30, inlinedAt: !99)"),
                ir.replace(", !dbg !23", ", !dbg !99"),
                ir.replace(", !20)", ")"),
                ir.replace("inlinedAt: !22", "inlinedAt: !24", 1),
                ir.replace("inlinedAt: !22", "inlinedAt: !99"),
                ir.replace("scope: !33", "scope: !32"),
                ir.replace("scope: !33", "scope: !99"),
                ir.replace('name: "q", scope: !31', 'name: "q", scope: !30'),
                ir.replace('name: "q", scope: !31', 'name: "q", scope: !34')
                .replace("line: 0, scope: !31", "line: 0, scope: !34") +
                '!34 = distinct !DILexicalBlock(scope: !31, line: 4)\n',
                ir.replace(INLINE, INLINE + "\n  " + INLINE.replace("!14,", "!16,")) +
                '!16 = !DILocalVariable(name: "r", scope: !31, type: !2)\n'):
            with self.subTest(ir=invalid):
                self.assertNotIn("field", geps(invalid)[0])

    def test_same_program_at_distinct_call_sites(self):
        # A second call to the same helper uses %p with a different type.
        debug = FRAMES + """
!41 = !DILocation(line: 0, scope: !31, inlinedAt: !24)
!42 = !DILocalVariable(name: "r", scope: !31, type: !2)
!43 = !DILocation(line: 3, scope: !32, inlinedAt: !24)
"""
        other = INLINE.replace("!14,", "!42,").replace("!21)", "!41)")
        code = INNER.replace("%v", "%x") + "\n  " + BYTE + ", !dbg !43"
        first, second = geps(module(code, INLINE + "\n  " + other, debug))
        self.assertEqual(first["field"]["struct"], "inner")
        self.assertEqual(second["field"]["struct"], "record")

    def test_frame_does_not_propagate_through_load(self):
        code = FOLLOW.replace("i64 8", "i64 8, !dbg !24", 1)
        src, dst = geps(module(code, BIND + "\n  " + INLINE, FRAMES.replace(*LINK_FIELD)))
        self.assertEqual(src["field"]["via"], "dbg_frame")
        self.assertNotIn("field", dst)

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_clang_inline_first_member(self):
        c = """
        struct pair { unsigned a, b; };
        struct record { struct pair p; unsigned c; };
        static inline __attribute__((always_inline)) unsigned sum(const struct pair *s) {
            return s->a + s->b;
        }
        unsigned get(const struct record *r) { return sum(&r->p) + r->c; }
        _Static_assert(__builtin_offsetof(struct pair, b) == 4, "b");
        _Static_assert(__builtin_offsetof(struct record, c) == 8, "c");
        """
        for target in ("x86_64-linux-gnu", "aarch64-linux-gnu"):
            with self.subTest(target=target):
                ir = subprocess.check_output(
                    ["clang", "--target=" + target, "-g", "-O2", "-S", "-emit-llvm",
                     "-x", "c", "-", "-o", "-"], text=True, input=c)
                self.assertCountEqual([i["field"] for i in geps(ir)], [
                    dict(struct="pair", path=["b"], offset_bits=32, via="dbg_frame"),
                    dict(struct="record", path=["c"], offset_bits=64, via="dbg_frame")])

    def test_pointer_loads(self):
        for load in ("load", "load volatile", "load atomic volatile"):
            code = FOLLOW.replace("load", load)
            if "atomic" in load:
                code = code.replace("%addr, align", "%addr acquire, align")
            src, dst = geps(module(code, debug=LINK))
            self.assertEqual(src["field"]["via"], "dbg")
            self.assertEqual(dst["field"], dict(struct="record", path=["next"],
                                                offset_bits=64, via="dbg_load"))

        # The block that defines %addr dominates the load but prints later.
        code = """br label %origin
read:
  %next = load ptr, ptr %addr
  %v = getelementptr i8, ptr %next, i64 8
  ret ptr %v
origin:
  %addr = getelementptr i8, ptr %p, i64 8
  br label %read"""
        ir = module(code, debug=LINK).replace("br label %read\n  ret ptr %v", "br label %read")
        dst, _ = geps(ir)
        self.assertEqual(dst["field"]["via"], "dbg_load")

    def test_pointer_storage_and_target_width(self):
        code = "%next = load ptr, ptr %p\n  " + BYTE.replace("%p", "%next")
        ir = module(code, "#dbg_declare(ptr %p, !1, !DIExpression(), !20)")
        ins, = geps(ir)
        self.assertEqual(ins["field"]["path"], ["pair", "value"])
        for layout in ("p:32:32", "e-p0:32:32-p1:64:64"):
            narrow = f'target datalayout = "{layout}"\n' + ir
            self.assertNotIn("field", geps(narrow)[0])
            narrow = narrow.replace("baseType: !3, size: 64", "baseType: !3, size: 32")
            self.assertEqual(geps(narrow)[0]["field"], ins["field"])

    def test_no_guess_for_loaded_pointer(self):
        for code in (
                FOLLOW.replace("i64 8", "i64 9", 1),
                FOLLOW.replace("i64 8", "i64 %idx", 1),
                FOLLOW.replace("load ptr", "load i64"),
                FOLLOW.replace("load ptr", "load ptr addrspace(1)"),
                FOLLOW.replace("ptr %addr", "ptr addrspace(1) %addr"),
                FOLLOW.replace("%next = load ptr, ptr %addr, align 8", "%next = freeze ptr %addr")):
            with self.subTest(code=code):
                self.assertNotIn("field", geps(module(code, debug=LINK))[-1])
        for debug in (
                DEBUG, LINK.replace("DW_TAG_structure_type", "DW_TAG_union_type"),
                LINK.replace("!7, !8", "!7, !8, !8"),
                LINK.replace("offset: 64", "offset: 64, flags: DIFlagBitField"),
                LINK.replace("size: 64, offset: 64", "size: 32, offset: 64"),
                LINK.replace("baseType: !3, size: 64", "baseType: !3, size: 64, dwarfAddressSpace: 1")):
            with self.subTest(debug=debug):
                self.assertNotIn("field", geps(module(FOLLOW, debug=debug))[-1])

    def test_explicit_bindings_take_priority(self):
        for reg in ("%next", "%p", "%addr"):
            conflict = BIND + "\n  " + BIND.replace("%p", reg) + "\n  " + (
                BIND.replace("%p", reg).replace("!1,", "!13,"))
            self.assertNotIn("field", geps(module(FOLLOW, conflict, LINK))[-1])
        direct = BIND + "\n  " + BIND.replace("%p", "%next")
        self.assertEqual(geps(module(FOLLOW, direct, LINK))[-1]["field"]["via"], "dbg")

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_clang_pointer_chains(self):
        c = """
        struct cell { unsigned char prefix; int n; };
        struct node { const struct node *next; struct { const struct cell *slot[3]; }; };
        int read_slot(const struct node *p) { return p->next->next->slot[2]->n; }
        _Static_assert(__builtin_offsetof(struct node, slot[2]) == 24, "slot");
        _Static_assert(__builtin_offsetof(struct cell, n) == 4, "value");
        """
        for target in ("x86_64-linux-gnu", "aarch64-linux-gnu"):
            with self.subTest(target=target):
                ir = subprocess.check_output(
                    ["clang", "--target=" + target, "-g", "-O2", "-S", "-emit-llvm",
                     "-x", "c", "-", "-o", "-"], text=True, input=c)
                self.assertEqual([i["field"] for i in geps(ir)], [
                    dict(struct="node", path=["slot[2]"], offset_bits=192, via="dbg_load"),
                    dict(struct="cell", path=["n"], offset_bits=32, via="dbg_load")])

    def test_assignment_storage(self):
        legacy = ("call void @llvm.dbg.assign(metadata i1 undef, metadata !13, "
                  "metadata !DIExpression(), metadata !25, metadata ptr %p, "
                  "metadata !DIExpression()), !dbg !20")
        for binding in (ASSIGN, legacy, ASSIGN.replace("i1 undef", "{ i32, i32 } undef")):
            with self.subTest(binding=binding):
                ins, = geps(module(binding=binding))
                self.assertEqual(ins["field"]["path"], ["pair", "value"])
        for binding in (
                ASSIGN.replace("DIExpression()", "DIExpression(DW_OP_LLVM_fragment, 0, 8)", 1),
                ASSIGN.replace("ptr %p, !DIExpression()", "ptr %p, !DIExpression(DW_OP_plus_uconst, 4)"),
                ASSIGN.replace("i1 undef", "ptr %p").replace("!25, ptr %p", "!25, ptr %q"),
                ASSIGN.replace("!13,", "!1,"),
                ASSIGN + "\n  #dbg_declare(ptr %p, !1, !DIExpression(), !20)"):
            with self.subTest(binding=binding):
                ins, = geps(module(binding=binding))
                self.assertNotIn("field", ins)

    def test_promoted_members(self):
        debug = DEBUG.replace('name: "pair", ', '').replace('name: "inner", ', '')
        for offset, name in ((8, "c"), (12, "value")):
            ins, = geps(module(BYTE.replace("12", str(offset)), debug=debug))
            self.assertEqual(ins["field"]["path"], [name])
        for invalid in (
                debug.replace("DW_TAG_structure_type, size: 64", "DW_TAG_union_type, size: 64"),
                debug.replace("size: 64, elements: !10", "size: 32, elements: !10"),
                debug.replace("baseType: !9", "baseType: !5")):
            ins, = geps(module(debug=invalid))
            self.assertNotIn("field", ins)

    def test_fixed_array(self):
        for offset, path in ((8, ["table"]), (12, ["table[0][0]", "value"]),
                             (32, ["table[1][0]"]), (52, ["table[1][2]", "value"])):
            ins, = geps(module(BYTE.replace("12", str(offset)), debug=ARRAY))
            self.assertEqual(ins["field"], dict(struct="record", path=path,
                                                offset_bits=offset * 8, via="dbg"))
        for offset in (9, 49, 53, 56):
            ins, = geps(module(BYTE.replace("12", str(offset)), debug=ARRAY))
            self.assertNotIn("field", ins)
        for invalid in (
                ARRAY.replace("count: 2", "count: -1"), ARRAY.replace("count: 2", "count: !99"),
                ARRAY.replace("count: 2", "count: 4"), ARRAY.replace("count: 2", "count: 5"),
                ARRAY.replace("lowerBound: 0", "lowerBound: 1"),
                ARRAY.replace("lowerBound: 0", "stride: 16"),
                ARRAY.replace("!16, !17", "!16, !99"),
                ARRAY.replace("size: 384, elements", "size: 192, elements"),
                ARRAY.replace("elements: !15", "flags: DIFlagVector, elements: !15")):
            with self.subTest(debug=invalid):
                ins, = geps(module(debug=invalid))
                self.assertNotIn("field", ins)

    def test_bindings(self):
        for binding in (BIND, "#dbg_declare(ptr %p, !13, !DIExpression(), !20)",
                        "call void @llvm.dbg.value(metadata ptr %p, metadata !1, metadata !DIExpression())",
                        "tail call void @llvm.dbg.declare(metadata ptr %p, metadata !13, metadata !DIExpression())"):
            with self.subTest(binding=binding):
                ins, = geps(module(binding=binding, types=""))
                self.assertEqual(ins["field"], dict(struct="record", path=["pair", "value"],
                                                    offset_bits=96, via="dbg"))

    def test_typed(self):
        ins, = geps(module(TYPED, ""))
        self.assertEqual(ins["field"], dict(struct="record", path=["pair", "value"],
                                            offset_bits=96, via="type"))
        first, = geps(module(TYPED.replace("i32 1, i32 1", "i32 0"), ""))
        self.assertEqual(first["field"]["path"], ["tag"])
        self.assertEqual(first["field"]["offset_bits"], 0)

    def test_dwarf_must_agree_with_ir_layout(self):
        ir = 'target datalayout = "e-i64:64"\n' + module(TYPED, "")
        self.assertEqual(geps(ir)[0]["field"]["offset_bits"], 96)
        self.assertNotIn("field", geps(ir.replace("offset: 32", "offset: 16"))[0])
        self.assertNotIn("field", geps(ir.replace("{ i8, i32 }", "<{ i8, i32 }>"))[0])

    def test_no_guess_for_offsets(self):
        for offset in ("-4", "0", "9", "13", "16", "%idx"):
            with self.subTest(offset=offset):
                ins, = geps(module(BYTE.replace("12", offset)))
                self.assertNotIn("field", ins)

    def test_no_guess_for_metadata(self):
        ambiguous = DEBUG + """
!14 = !DILocalVariable(name: "q", type: !15)
!15 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !9, size: 64)
"""
        for ir in (
                module(debug=""), module(binding=""),
                module(binding=BIND.replace("DIExpression()", "DIExpression(DW_OP_deref)")),
                module(binding=BIND + "\n  " + BIND.replace("!1,", "!14,"), debug=ambiguous),
                module(debug=DEBUG.replace("DW_TAG_structure_type", "DW_TAG_union_type")),
                module(debug=DEBUG.replace("offset: 32", "offset: 32, flags: DIFlagBitField")),
                module(debug=DEBUG.replace("!11, !12", "!11, !12, !12")),
                module(debug=DEBUG.replace("!11, !12", "!11, !99")),
                module(debug=DEBUG.replace("baseType: !4", "baseType: !3")),
                module(TYPED, types=TYPES.replace("i8, i32", "i8, [3 x i8], i32")),
                module(TYPED, types=TYPES.replace("i8, i32", "i8, i64")),
                module(TYPED, debug=DEBUG + '!23 = !DICompositeType(tag: DW_TAG_structure_type, '
                       'name: "record", elements: !6)\n')):
            with self.subTest(ir=ir):
                ins, = geps(ir)
                self.assertNotIn("field", ins)

    def test_annotations_are_local_and_nonsemantic(self):
        a, = K.parse_ll(module())
        b, = K.parse_ll(module(debug=DEBUG.replace('"value"', '"other"')))
        self.assertEqual(K.canon_fn(a), K.canon_fn(b))
        self.assertEqual(K.emit_block(a["blocks"][0], a), K.emit_block(b["blocks"][0], b))
        self.assertEqual(a["blocks"][0][1][0]["field"]["path"][-1], "value")
        self.assertEqual(b["blocks"][0][1][0]["field"]["path"][-1], "other")

    def test_json_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            db = [{"file": "one/a.c"}, {"file": "two/a.c"}]
            (root / "compile_commands.json").write_text(json.dumps(db))
            for entry in db:
                Path(K.ll_path(tmp, entry)).write_text(module())
            subprocess.run([sys.executable, K.__file__, "--ir-only", "--build-dir", tmp, "--work-dir", tmp,
                            "--jobs", "1", "--json", str(root / "report")],
                           check=True, capture_output=True)
            report = json.loads((root / "report").read_text())
            self.assertEqual(report["gep_fields"], [
                dict(source=e["file"], function="get", result="%v", base="%p",
                     struct="record", path=["pair", "value"], offset_bits=96, via="dbg")
                for e in db])

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_clang_optimized_arrays(self):
        c = """
        struct pair { char a; int value; };
        struct rec { int id; struct { int x; struct pair table[2][3]; }; int data[4]; };
        extern void escape(struct rec *);
        int local(void) { struct rec r = {0}; escape(&r); return r.table[1][2].value; }
        int get(const struct rec *p) { return p->table[1][2].value; }
        int scalar(const struct rec *p) { return p->data[2]; }
        _Static_assert(__builtin_offsetof(struct rec, table[1][2].value) == 52, "table");
        _Static_assert(__builtin_offsetof(struct rec, data[2]) == 64, "data");
        """
        for target in ("x86_64-linux-gnu", "aarch64-linux-gnu"):
            with self.subTest(target=target):
                ir = subprocess.check_output(
                    ["clang", "--target=" + target, "-g", "-O2", "-S", "-emit-llvm",
                     "-x", "c", "-", "-o", "-"], text=True, input=c)
                fields = [(i["field"]["path"], i["field"]["offset_bits"]) for i in geps(ir)]
                self.assertEqual(fields, [(["table[1][2]", "value"], 416)] * 2 + [(["data[2]"], 512)])

    @unittest.skipUnless(shutil.which("clang"), "requires clang")
    def test_clang(self):
        c = """
        struct inner { char c; int value; };
        struct record { unsigned long tag; struct inner pair; };
        int get(const struct record *p) { return p->pair.value; }
        """
        for target in ("x86_64-linux-gnu", "aarch64-linux-gnu"):
            for opt in ("-O0", "-O2"):
                with self.subTest(target=target, opt=opt):
                    ir = subprocess.check_output(
                        ["clang", "--target=" + target, "-g", opt, "-S", "-emit-llvm",
                         "-x", "c", "-", "-o", "-"], text=True, input=c)
                    fields = [ins["field"] for ins in geps(ir)]
                    self.assertEqual([part for f in fields for part in f["path"]], ["pair", "value"])
                    self.assertEqual(sum(f["offset_bits"] for f in fields), 96)

    def test_sign_bit_literals_are_not_positive_offsets(self):
        read = K.nonnegative_index
        self.assertEqual([read("i8", "255"), read("i8", "-1"), read("i8", "127"),
                          read("i64", "255")], [None, None, 127, 255])

if __name__ == "__main__":
    unittest.main()
