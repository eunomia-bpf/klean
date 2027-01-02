"""Field dispatch replay. Set VMLINUX and KLEAN_IR for the linked Linux run."""
import json
import os
from pathlib import Path
import shlex
import shutil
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

    @unittest.skipUnless(os.getenv("VMLINUX") or os.getenv("KLEAN_IR"), "external Linux artifacts required")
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
