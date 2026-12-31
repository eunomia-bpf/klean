"""Member recovery on LLVM IR with and without optimization."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import kernel_extract as K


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


if __name__ == "__main__":
    unittest.main()
