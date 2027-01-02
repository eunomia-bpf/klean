"""Check the source join and kernel replay against a small linked executable."""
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
                identity = {k: site[k] for k in ("source", "function", "block", "index")}
                print(json.dumps(site), file=raw)
                barrier = linked.ssa.linked_barrier(site)
                category = "emptyMemoryClobber" if barrier else "x86lean"
                print(json.dumps(dict(**identity, site_sha256="stale", category=category,
                                      instruction=None if barrier else "op",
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
        self.assertEqual(len(dict(linked.candidates(self.work))), 1)

    def executable(self, count, body=None):
        path = self.work / "sample"
        asm = """.text
.globl example
.type example,@function
example:
""" + (body or "  movq %fs:cell, %r9\n" * count) + """  ret
.size example, .-example
.data
.type cell,@object
cell: .quad 0
.size cell, 8
"""
        subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,example", "-x", "assembler",
                        "-", "-o", path], cwd=self.work, input=asm, text=True, check=True)
        return path

    def test_repeated_family_and_distinct_effects(self):
        ptr = "ptr nonnull elementtype(i64) @cell"
        inc = dict(self.site, result=None, text="incq %gs:$0", signature="void", operands=[ptr, ptr],
                   constraints="=*m,*m,~{dirflag},~{fpsr},~{flags}")
        dec = dict(inc, index=1, text="decq %gs:$0", result="%2", signature="i8", flags=["sideeffect"],
                   constraints="=*m,={@cce},*m,~{memory},~{dirflag},~{fpsr},~{flags}",
                   clobbers=["memory", *inc["clobbers"]])
        mov = dict(self.site, index=2, text="movq %gs:$1, $0", operands=[ptr],
                   constraints="=r,*m,~{dirflag},~{fpsr},~{flags}")
        sites = [inc, dec, mov, dict(mov, index=3, result="%4")]
        self.inventory(sites)
        body = "  movq %gs:cell(%rip), %r10\n  decq %gs:cell(%rip)\n  incq %gs:cell(%rip)\n"
        short = linked.linked_array.Elf(self.executable(0, body))
        selected = dict(linked.candidates(self.work))
        self.assertEqual(len(list(linked.proposals(short, selected))), 2)
        binary = self.executable(0, body + "  movq %gs:cell(%rip), %rax\n")
        summary, closed = linked.replay(self.work, binary)
        self.assertEqual(summary["sites"], 4)
        self.assertEqual(closed, {json.dumps(s, sort_keys=True) for s in sites})
        rows = list(map(json.loads, (self.work / "inline-linked.jsonl").read_text().splitlines()))
        self.assertEqual(len({r["pc"] for r in rows}), 4)
        self.assertTrue(all(r["relative"] for r in rows))
        self.assertEqual({r["register"] for r in rows if r["multiplicity"] == 2}, {"r10", "rax"})
        for bad in (dict(dec, operands=[ptr, ptr + "2"]), dict(dec, result=None),
                    dict(dec, constraints=dec["constraints"].replace("cce", "ccne")),
                    dict(mov, signature="i32"), dict(mov, text="movq %gs:$2, $0")):
            self.assertIsNone(linked.discharge.segment_family(bad))

    def test_linked_read_allocations(self):
        scan = dict(self.site, text="tzcnt $1,$0", operands=["i64 %v"],
                    constraints="=r,r,~{dirflag},~{fpsr},~{flags}")
        bt = dict(self.site, text=" btq  $2,$1", index=1, result="%2", signature="i8",
                  flags=["sideeffect"], clobbers=["memory", *scan["clobbers"]],
                  operands=["ptr elementtype(i64) %addr", "i64 %bit"],
                  constraints="={@ccc},*m,Ir,~{memory},~{dirflag},~{fpsr},~{flags}")
        lea = dict(self.site, text="lea 0(%rip), $0", index=2, result="%3", operands=[],
                   constraints="=r,~{dirflag},~{fpsr},~{flags}")
        self.inventory([scan, bt, lea])
        body = "  tzcntq %r9,%r11\n  btq %rcx,8(%rdi)\n  leaq 0(%rip),%rax\n"
        binary = self.executable(0, body)
        summary, closed = linked.replay(self.work, binary)
        self.assertEqual(summary["sites"], 3)
        self.assertEqual(closed, {json.dumps(s, sort_keys=True) for s in (scan, bt, lea)})
        for bad in (dict(scan, constraints=scan["constraints"].replace("=r", "=m")),
                    dict(scan, signature="i32"), dict(bt, text="btsq $2,$1"),
                    dict(bt, callbr=True), dict(lea, text="lea 8(%rip), $0")):
            self.assertIsNone(linked.read_family(bad))
        wrong = self.executable(0, "  tzcntl %eax,%ecx\n  btsq %rcx,8(%rdi)\n  leaq 8(%rip),%rax\n")
        self.assertFalse(list(linked.proposals(linked.linked_array.Elf(wrong),
                                               dict(linked.candidates(self.work)))))

    def test_empty_cuts_and_locked_masks(self):
        cc = ["dirflag", "fpsr", "flags"]
        tail = ",~{dirflag},~{fpsr},~{flags}"
        cut = dict(self.site, result=None, text="", signature="void", operands=[],
                   kind="emptyMemoryClobber", flags=["sideeffect"],
                   constraints="~{memory}" + tail, clobbers=["memory", *cc])
        ptr = "ptr elementtype(i8) %p"
        set_bit = dict(cut, index=2, kind="x86LockRmw", text="lock orb ${1:b},$0",
                       constraints="=*m,iq,*m,~{memory}" + tail, operands=[ptr, "i32 2", ptr])
        clear = dict(set_bit, index=3, text="lock andb ${1:b},$0", operands=[ptr, "i32 -5", ptr],
                     constraints="=*m,iq,*m" + tail, clobbers=cc)
        store = dict(cut, index=4, kind="unknown", text="movq $1, %gs:$0",
                     operands=["ptr nonnull elementtype(i64) @cell", "i64 %src"],
                     constraints="=*m,re" + tail, clobbers=cc)
        sites = [cut, dict(cut, index=1), set_bit, clear, store]
        self.inventory(sites)
        binary = self.executable(0, "  lock orb $2,8(%rdi)\n  lock andb $-5,(%r8,%r9,4)\n"
                                    "  movq %rdx,%gs:cell(%rip)\n")
        summary, closed = linked.replay(self.work, binary)
        self.assertEqual(closed, {json.dumps(s, sort_keys=True) for s in sites})
        self.assertEqual(summary["by_instruction"], dict(barrier=2, lock_or=1, lock_and=1, store=1))
        rows = list(map(json.loads, (self.work / "inline-linked.jsonl").read_text().splitlines()))
        self.assertEqual(rows[0]["binding"], rows[1]["binding"])
        self.assertEqual(rows[0]["pc"], rows[2]["pc"])
        _, segments, _ = linked.translated.layout(binary.read_bytes())
        j = linked.translated.executable(segments, rows[2]["pc"], len(rows[2]["bytes"]))
        proof = self.work / "InlineReplay.lean"
        with proof.open("a") as out:
            for ns, slot, changes in [
                ("LinkedBarrier", 0, ["code.bytes := [144]", "code.pc := 0", "keys := sites2"]),
                ("LinkedMask", 2, ["base := .rsi", "disp := 7", "mask := 4", "setBits := false",
                                   "keys := sites0"]),
                ("LinkedInline", 4, ["family := .store .rax", "width := .d"])]:
                for change in changes:
                    print(f"example : Solver.EndToEnd.{ns}.inspect binary virt{j} "
                          f"{{ binding{slot} with {change} }} = false := by decide +kernel", file=out)
        linked.translated.check_proof(self.work, proof)
        for bad in (dict(set_bit, operands=[ptr, "i32 2", ptr + "2"]),
                    dict(set_bit, operands=[ptr, "i32 2", ptr, ptr]),
                    dict(set_bit, text="lock orb ${1:b},$0; movb %al,(%rdi)"),
                    dict(set_bit, signature="i32"), dict(clear, callbr=True),
                    dict(store, text="movl $1, %gs:$0")):
            self.assertIsNone(linked.write_family(bad))
        self.inventory([set_bit])
        for body in ("orb $2,(%rdi)", "lock orl $2,(%rdi)", "lock orb $3,(%rdi)",
                     "lock orb $2,%gs:(%rdi)", "lock orb $2,(%rdi)\nlock orb $2,(%rsi)"):
            elf = linked.linked_array.Elf(self.executable(0, body + "\n"))
            self.assertFalse(list(linked.proposals(elf, dict(linked.candidates(self.work)))))

    def test_unique_fetch_and_exact_operands(self):
        elf = linked.linked_array.Elf(self.executable(2))
        self.assertFalse(list(linked.proposals(elf, dict(linked.candidates(self.work)))))
        binary = self.executable(1)
        summary, closed = linked.replay(self.work, binary)
        self.assertEqual(summary["sites"], 1)
        receipt = json.loads((self.work / "inline-linked.jsonl").read_text())
        self.assertEqual(closed, {json.dumps(self.site, sort_keys=True)})
        self.assertEqual(receipt["site_sha256"], "stale")
        self.assertEqual(receipt["register"], "r9")
        _, segments, _ = linked.translated.layout(binary.read_bytes())
        j = linked.translated.executable(segments, receipt["pc"], len(receipt["bytes"]))
        proof = self.work / "InlineReplay.lean"
        with proof.open("a") as out:
            for change in ("family := .mov .rax", "relative := true", 'operand := "other"', "code.bytes := [144]"):
                print(f"example : inspect binary virt{j} {{ binding0 with {change} }} = false "
                      ":= by decide +kernel", file=out)
        linked.translated.check_proof(self.work, proof)


if __name__ == "__main__":
    unittest.main()
