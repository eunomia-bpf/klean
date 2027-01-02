"""Field dispatch replay. Set VMLINUX and KLEAN_IR for the linked Linux run."""
from io import StringIO
import json
import os
from pathlib import Path
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
import field_contract

FIXTURE = Path(__file__).with_name("FieldContract.lean")
LEDGER = ROOT / "docs/field-contract-ledger.json"


def compile_module(build, out):
    """Use the supplied build's Clang flags and headers without modifying it."""
    commands = json.loads((build / "compile_commands.json").read_text())
    command, = [item["command"] for item in commands if item["file"].endswith("/fs/proc/inode.c")]
    args = shlex.split(command)
    cc = shutil.which(args[0]) or shutil.which("clang-19")
    flags = [arg for arg in args[1:args.index("-c")]
             if not arg.startswith(("-Wp,", "-DKBUILD", "-D__KBUILD"))]
    source = ROOT / "usecases/linux/module/snapshot.c"
    cmd = [cc, *flags, "-DMODULE", '-DKBUILD_MODNAME="snapshot"', '-DKBUILD_BASENAME="snapshot"',
           "-D__KBUILD_MODNAME=snapshot", source]
    ir, obj = out / "snapshot.ll", out / "snapshot.o"
    subprocess.run([*cmd, "-S", "-emit-llvm", "-o", ir], cwd=build, check=True)
    subprocess.run([*cmd, "-c", "-o", obj], cwd=build, check=True)
    return ir, obj


class FieldContractTest(unittest.TestCase):
    def check_lean(self, source):
        return subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true", "--json", "--stdin"],
                              cwd=ROOT, input=source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"), text=True)

    def test_b4(self):
        result = self.check_lean(FIXTURE.read_text())
        self.assertEqual(result.returncode, 0, result.stdout)

    def reject(self, before, after, expected="base.effects = base.writers"):
        source = FIXTURE.read_text()
        self.assertEqual(source.count(before), 1)
        result = self.check_lean(source.replace(before, after))
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertEqual(result.returncode, 1, result.stdout)
        # A later use can also fail. Require the intended proof to fail first,
        # and reject parser, resource and infrastructure errors anywhere.
        errors = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertTrue(errors, result.stdout)
        for error in errors:
            self.assertEqual(error["severity"], "error", result.stdout)
            self.assertRegex(error["data"], r"(?s)^(Application type mismatch:|"
                             r"Tactic `decide` proved that the proposition.*is false$)")
        self.assertIn(expected, errors[0]["data"])

    def test_step_bound(self):
        self.reject("⟨3, none, 0⟩", "⟨8, none, 0⟩", "first.cost ≤ 7")

    def test_write_frame(self):
        self.reject("⟨5, none, 0⟩", "⟨5, some 12, 0⟩", "second.store = none")

    def test_hidden_store(self):
        self.reject("[initial, update]⟩", "[initial]⟩")

    def test_raw_copy(self):
        self.reject("0⟩, 16, none", "0⟩, 17, none")

    def test_unresolved_assembly(self):
        self.reject('.memcpy, 3, some ⟨"Operations", 0⟩, 16', '.assembly, 3, none, 8')

    def test_raw_cast(self):
        self.reject('.memcpy, 3, some ⟨"Operations", 0⟩, 16',
                    '.cast, 3, some ⟨"Operations", 23⟩, 8')

    def test_offset(self):
        self.reject('reader : FieldId := ⟨"Operations", 16⟩', 'reader : FieldId := ⟨"Operations", 8⟩',
                    "writer_coverage baseInv")

    def test_type(self):
        self.reject('reader : FieldId := ⟨"Operations", 16⟩', 'reader : FieldId := ⟨"Other", 16⟩',
                    "writer_coverage baseInv")

    def test_resource(self):
        self.reject("⟨3, none, 0⟩", "⟨3, none, 1⟩", "first.delta = 0")

    def test_bad_extension(self):
        self.reject("⟨7, none, 0⟩", "⟨9, none, 0⟩", "plugin.cost ≤ 7")

    def test_graph_ordinals(self):
        lines = ["import Solver.CallGraph.FieldContract", "open Klean.Llvm Solver.CallGraph"]
        for i, head in enumerate(("", "invoke void @other() to label %next unwind label %fail",
                                  "callbr void @other() to label %next [label %fail]")):
            text = "define void @use(ptr %obj) {\nentry:\n"
            if head:
                text += f"  {head}\nnext:\n"
            text += """  %addr = getelementptr i8, ptr %obj, i64 8
  %fn = load ptr, ptr %addr
  call void %fn()
  ret void
fail:
  ret void
}
"""
            row, = field_contract.scc.scan("input.ll", None, set(), {}, text=text)
            fn, = field_contract.extract.iter_functions(text)
            body = StringIO()
            field_contract.extract.emit_lean_fn(body, fn)
            count = len(row["sites"])
            self.assertEqual(count, 2 if head else 1)
            lines += [f"namespace Case{i}", body.getvalue().split("\ndef asmSites_")[0],
                      f"example : Relocation.readsField fn_use 0 8 false (some {count}) = "
                      f"{'false' if head else 'true'} := by decide +kernel",
                      # A shifted ordinal must not certify: index 0 is the direct
                      # call when a head call precedes the indirect site, and an
                      # out-of-range index never reaches a site. A wrong site
                      # count must also refuse, even at the true ordinal.
                      f"example : Relocation.readsField fn_use {count} 8 false (some {count}) = false := by decide +kernel",
                      f"example : Relocation.readsField fn_use 0 8 false (some {count + 1}) = false := by decide +kernel",
                      f"end Case{i}"]
        result = self.check_lean("\n".join(lines))
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_shared_candidate_is_open(self):
        site = dict(targets=[0], needs_ownership=False, block=0)
        rows = [dict(sites=[]), dict(sites=[site, dict(site, needs_ownership=True)])]
        components = [dict(members=[i], effects=[], recursive=False) for i in range(2)]
        bodies = {i: [("entry", 1, [])] for i in range(2)}
        self.assertEqual(field_contract.scc.read_only_plan(rows, components, bodies), [0])
        self.assertEqual(list(field_contract.scc.step_plan(rows, components, bodies)), [0])

    def test_module_receipts(self):
        with tempfile.TemporaryDirectory() as tmp:
            obj, code, image = (Path(tmp) / name for name in ("table.o", "code.o", "image"))
            def assemble(path, text):
                subprocess.run(["clang", "-x", "assembler", "-c", "-", "-o", path],
                               input=text, text=True, check=True)
            assemble(obj, ".section .rodata\n.type ops,@object\nops: .quad target\n.size ops,8\n")
            assemble(code, ".globl target\n.type target,@function\ntarget: ret\n.size target,1\n")
            subprocess.run(["ld", "-e", "target", "-o", image, code], check=True)
            rel = field_contract.module_entry(obj, image, "ops", 0, "target")
            entry = field_contract.scc.render_entry([dict(name="target")], "ops", 0, 0, rel)
            lines = ["import Solver.CallGraph.FieldContract", "import Solver.Certificate.LoadMap",
                     "open Solver.Binary.Artifact Solver.CallGraph Solver.CallGraph.Field.SSA",
                     f"def receipt : Relocation.Entry := {entry}"]
            def literal(name, data):
                path = Path(tmp) / name
                path.write_bytes(data)
                lines.append(f'noncomputable def {name} : File := load_map% "{path}"')
            raw = obj.read_bytes()
            literal("table", raw)
            linked = image.read_bytes()
            literal("exe", linked)
            headers, _ = field_contract.symbols(raw)
            off = headers[rel["rela"]][4] + 24 * rel["index"]
            for name, pos in (("badKind", off + 8), ("badSymbol", off + 12)):
                data = bytearray(raw)
                data[pos] = 0
                literal(name, data)
            literal("unlinked", linked[:16] + b"\x01" + linked[17:])
            ph, = struct.unpack_from("<Q", linked, 32)
            base, = struct.unpack_from("<Q", linked, ph + 16)
            data = bytearray(linked)
            data[ph + 4] |= 2
            literal("writableImage", data)
            for arg, expected in (("table exe", "true"), ("badKind exe", "false"),
                                  ("badSymbol exe", "false"), ("table unlinked", "false")):
                lines.append(f"example : imported {arg} receipt = {expected} := by decide +kernel")
            lines += [f"example : protectedSlot exe {base} = true := by decide +kernel",
                      f"example : protectedSlot writableImage {base} = false := by decide +kernel"]
            result = self.check_lean("\n".join(lines))
            self.assertEqual(result.returncode, 0, result.stdout)

    @unittest.skipUnless(os.getenv("VMLINUX") and os.getenv("KLEAN_IR"), "external Linux artifacts required")
    def test_live(self):
        image = Path(os.environ["VMLINUX"]).resolve()
        ir = Path(os.environ["KLEAN_IR"]).resolve()
        with tempfile.TemporaryDirectory() as tmp:
            inputs = compile_module(image.parent, Path(tmp))
            fields, extension = field_contract.verify(ir, image, *inputs, "snapshot_ops", 2, "proc_reg_llseek")
        self.assertGreaterEqual(len({(x["record"], x["byte_offset"]) for x in fields}), 10)
        sites = {(s["caller"], s["ordinal"]) for x in fields for s in x["sites"]}
        self.assertGreaterEqual(len(sites), 50)
        self.assertEqual(len(sites), sum(x["C"] for x in fields))
        expected = json.loads(LEDGER.read_text())
        self.assertEqual(expected["fields"], fields)
        self.assertEqual(expected["extension"], extension)
