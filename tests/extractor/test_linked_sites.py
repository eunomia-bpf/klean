"""Check the source join and kernel replay against a small linked executable."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
import linked_sites as linked


class LinkedSites(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        self.site = dict(source="sample.c", function="example", block="entry", index=0,
                         result="%1", successors=[], triple="x86_64-unknown-linux-gnu",
                         callbr=False, text="movq %fs:${1:a}, $0", flags=[], kind="unknown",
                         constraints="=r,i,~{dirflag},~{fpsr},~{flags}",
                         clobbers=["dirflag", "fpsr", "flags"], signature="i64",
                         operands=["ptr nonnull @cell"])
        self.inventory([self.site])

    def inventory(self, sites, extra=None):
        functions = {"example@sample.c": "a"}
        if extra:
            functions[extra] = "b"
        (self.work / "extract.json").write_text(json.dumps(dict(function_hashes=functions)))
        with (self.work / "sites.jsonl").open("w") as raw, (self.work / "asm-index.jsonl").open("w") as index:
            for site in sites:
                key = sha256(json.dumps(site, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
                print(json.dumps(site), file=raw)
                print(json.dumps(dict(site_sha256=key, category="x86lean", instruction="op",
                                      machine_effect="opMachine")), file=index)

    def test_ambiguous_or_branching_sites(self):
        self.assertEqual(len(dict(linked.candidates(self.work))), 1)
        self.inventory([self.site], "example@other.c")
        self.assertFalse(dict(linked.candidates(self.work)))
        self.inventory([self.site, dict(self.site, index=1)])
        self.assertFalse(dict(linked.candidates(self.work)))
        self.inventory([dict(self.site, callbr=True)])
        self.assertFalse(dict(linked.candidates(self.work)))
        (self.work / "sites.jsonl").write_text(json.dumps(self.site))
        with self.assertRaisesRegex(ValueError, "mapping mismatch"):
            list(linked.candidates(self.work))

    def executable(self, count):
        path = self.work / "sample"
        asm = """.text
.globl example
.type example,@function
example:
""" + "  movq %fs:cell, %r9\n" * count + """  ret
.size example, .-example
.data
.type cell,@object
cell: .quad 0
.size cell, 8
"""
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,example", "-x", "assembler",
                        "-", "-o", path], cwd=self.work, input=asm, text=True, check=True)
        return path

    def test_unique_fetch_and_exact_operands(self):
        elf = linked.linked_array.Elf(self.executable(2))
        self.assertFalse(list(linked.proposals(elf, dict(linked.candidates(self.work)))))
        binary = self.executable(1)
        summary, closed = linked.replay(self.work, binary)
        self.assertEqual(summary["sites"], 1)
        receipt = json.loads((self.work / "inline-linked.jsonl").read_text())
        self.assertEqual(closed, {receipt["site_sha256"]})
        self.assertEqual(receipt["register"], "r9")
        _, segments, _ = linked.translated.layout(binary.read_bytes())
        j = linked.translated.executable(segments, receipt["pc"], len(receipt["bytes"]))
        proof = self.work / "InlineReplay.lean"
        with proof.open("a") as out:
            for change in ("dst := .rax", 'operand := "other"', "code.bytes := [144]"):
                print(f"example : inspect binary virt{j} {{ load0 with {change} }} = false "
                      ":= by decide +kernel", file=out)
        linked.translated.check_proof(self.work, proof)


if __name__ == "__main__":
    unittest.main()
