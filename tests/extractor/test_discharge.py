"""After lake build, run python3 -m unittest discover -s tests/extractor."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))
sys.path.insert(0, str(ROOT / "solver" / "isa"))
import discharge as D
import extract as K


def extract(body, target="x86_64"):
    ir = f'''target triple = "{target}-linux-gnu"
define void @f(ptr %p, i32 %v) {{
entry:
  {body}
  ret void
}}
'''
    fn, = K.iter_functions(ir)
    return [dict(source="sample.c", function="f", **site) for site in K.asm_sites(fn)]


X86 = r'''call void asm sideeffect "", "~{memory}"()
  call void asm sideeffect "incq %gs:$0", "=*m,*m"(ptr elementtype(i64) %p, ptr elementtype(i64) %p)
  %a = call i32 asm "lock;\0A\09xaddl $0, $1", "=r,=*m,0,*m"(ptr elementtype(i32) %p, i32 %v, ptr elementtype(i32) %p)
  %b = call i32 asm "lock xaddl %0, %1", "=r,=*m,0,*m"(ptr elementtype(i32) %p, i32 %a, ptr elementtype(i32) %p)
  %c = call i32 asm "lock cmpxchgl $2,$1", "={ax},=*m,r,0,*m"(ptr elementtype(i32) %p, i32 %a, i32 %b, ptr elementtype(i32) %p)
  %d = call i32 asm "bsfl $1,$0", "=r,r"(i32 %c)
  %e = call i32 asm "bsrl $1,$0", "=r,r"(i32 %d)
  %f = call i32 asm "bswap $0", "=r,0"(i32 %e)
  call void asm "lock btsl $1,$0", "=*m,I,*m"(ptr elementtype(i32) %p, i32 8, ptr elementtype(i32) %p)
  callbr void asm sideeffect "jmp ${0:l}", "!i"()
          to label %fall [label %exit]
fall:
  call void asm sideeffect "cli", "~{memory}"()
  br label %exit
exit:
  call void asm sideeffect "mfence", "~{memory}"()'''

ARM = r'''%a = call i32 asm "add ${0:w}, ${1:w}, ${2:w}", "=r,r,r"(i32 %v, i32 3)
  call void asm sideeffect "eor x0,x1,x2", "~{x0}"()
  call void asm sideeffect "nop", ""()
  call void asm sideeffect "dmb ish", "~{memory}"()
  %b = call i32 asm ".arch_extension lse\0A\09ldaddal ${2:w}, ${0:w}, $1", "=r,=*Q,r,*Q"(ptr elementtype(i32) %p, i32 %a, ptr elementtype(i32) %p)'''


class DischargeTest(unittest.TestCase):
    def test_both_isa_steps(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            sites = work / "sites.jsonl"
            report, index = work / "report.json", work / "index.jsonl"
            rows = extract(X86) + [dict(row, source="arm.c") for row in extract(ARM, "aarch64")]
            for template, arch in (("bswapq %rax", "x86_64"), ("rev x0, x1", "aarch64")):
                row, = extract(f'call void asm sideeffect "{template}", ""()', arch)
                rows.append(dict(source=row.pop("source"), function=row.pop("function"), site=row))
            sites.write_text("".join(json.dumps(row) + "\n" for row in rows))
            subprocess.run([sys.executable, D.__file__, sites, "--json", report,
                            "--mapping", index, "--lean-dir", work], check=True)
            data = json.loads(report.read_text())
            self.assertEqual(data["counts"], {"sites": 19, "emptyMemoryClobber": 1,
                                              "x86lean": 11, "LNSym": 4, "PrivAsmTCB": 2,
                                              "emptyRegister": 0, "x86System": 1})
            self.assertEqual(data["through_first_callbr"]["sites"], 17)
            self.assertEqual(data["certificates"], 15)
            mapped = [json.loads(line) for line in index.read_text().splitlines()]
            self.assertEqual(len(mapped), len(rows))
            self.assertEqual(data["functions"], {"with_sites": 2, "with_residual": 1,
                                                 "all_sites_discharged": 1})
            self.assertEqual(mapped[2]["instruction"], mapped[3]["instruction"])
            self.assertNotEqual(mapped[2]["site_sha256"], mapped[3]["site_sha256"])
            self.assertEqual(mapped[9]["cfg"][0]["successors"], ["%exit"])
            self.assertEqual(mapped[9]["llvm_successors"], ["%fall", "%exit"])
            self.assertEqual(mapped[10]["category"], "x86System")
            self.assertEqual(data["platform_obligations"], {"cli": 1})
            self.assertEqual(data["coverage"]["ClosedForProperty"], 0)
            self.assertEqual(sum(data["residual_debt"].values()), 2)
            evidence = data["instructions"]
            gs, xadd, arm = [evidence[mapped[i]["instruction"]] for i in (1, 2, 12)]
            self.assertIn("seg := some .gs", gs["instr"])
            self.assertEqual(gs["bytes"], "6548ff06")
            self.assertIn("lock := true", xadd["instr"])
            self.assertEqual(xadd["bytes"], "f00fc10e")
            self.assertEqual(arm["word"], "0x0b020020")
            self.assertEqual(arm["bytes"], "2000020b")
            self.assertEqual(evidence[mapped[16]["instruction"]]["reason"], "lse")
            self.assertNotIn("theorem", evidence[mapped[16]["instruction"]])

            self.assertEqual(evidence[mapped[17]["instruction"]]["bytes"], "480fc8")
            self.assertEqual(evidence[mapped[18]["instruction"]]["word"], "0xdac00c20")

    def test_descriptor_tables(self):
        rows = extract("""call void asm sideeffect "lidt $0", "*m,~{memory}"(ptr elementtype([10 x i8]) %p)
  call void asm sideeffect "lgdtq $0", "*m"(ptr elementtype([10 x i8]) %p)
  call void asm sideeffect "sidt $0", "=*m"(ptr elementtype([10 x i8]) %p)
  call void asm sideeffect "sgdt $0", "=*m"(ptr elementtype([10 x i8]) %p)""")
        load, _, store, _ = rows
        bad = [dict(load, text="lidt $0; nop"), dict(store, constraints="*m"),
               dict(load, operands=["i64 0"]), dict(load, text="lidt $1"),
               dict(store, text="sgdt $0; nop"), dict(load, flags=[]),
               dict(load, triple="i386-unknown-linux-code16")]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows + bad), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
        self.assertEqual(report["counts"]["x86System"], 4)
        self.assertEqual(report["MissingBinaryBinding"], len(index))
        self.assertEqual(report["residual_debt"], {"MissingPrivilegeSemantics": len(bad)})
        for row, expected in zip(index[:4], ("0f011e", "0f0116", "0f010e", "0f0106"), strict=True):
            self.assertEqual(report["instructions"][row["instruction"]]["bytes"], expected)
            self.assertEqual(row["cfg"][0]["compiler_barrier"], expected == "0f011e")

    def test_repeat_store(self):
        rows = []
        for suffix, bits in zip("bwlq", (8, 16, 32, 64)):
            row, = extract(f'%r = call {{ ptr, i64 }} asm sideeffect "rep stos{suffix}", '
                           f'"={{di}},={{cx}},{{ax}},0,1,~{{memory}}"(i{bits} 42, ptr %p, i64 3)')
            rows.append(row)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["x86_groups"], {"repeatStore": 4})
            self.assertEqual(report["MissingBinaryBinding"], 4)
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            for n, code in enumerate(("f3aa", "f366ab", "f3ab", "f348ab")):
                edge, = index[n]["cfg"]
                self.assertEqual(edge["operand_bytes"], 1 << n)
                self.assertTrue(edge["compiler_barrier"])
                self.assertEqual(edge["access"], "external")
                entry = report["instructions"][index[n]["instruction"]]
                self.assertEqual(entry["bytes"], code)
                self.assertEqual(entry["machine_lemma"], "Solver.Isa.RepeatStore.simulation")
            (ops, _), = D.project(rows[0], D.lower(rows[0]))
            bad = work / "WrongSize.lean"
            bad.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("f3ab"), "wrong"))
            result = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)

        for change in (dict(result=None), dict(signature="{ ptr, i32 }"),
                       dict(operands=["i16 42", "ptr %p", "i64 3"]),
                       dict(operands=["i8 42", "ptr %p", "i32 3"]),
                       dict(constraints="={di},={cx},{ax},1,0,~{memory}"),
                       dict(constraints="={di},={cx},{ax},0,1", clobbers=[])):
            with self.assertRaises(ValueError):
                D.project(dict(rows[0], **change), "unsupported")
        self.assertFalse(D.project(dict(rows[0], text="rep stosb; nop"), "unsupported"))

    def test_cpuid_registers_and_order(self):
        rows = extract("""%a = call { i32, i32, i32, i32 } asm sideeffect "cpuid", "={ax},={bx},={cx},={dx},0,2,~{memory}"(i32 %v, i32 1)
  %b = call i32 asm "cpuid", "={ax},{ax},~{ebx},~{ecx},~{edx}"(i32 0)
  %c = call { i32, i32, i32 } asm "cpuid", "={ax},={bx},={cx},{ax},{cx},~{edx}"(i32 7, i32 0)
  call void asm sideeffect "mfence", "~{memory}"()""")
        full, partial, _, fence = rows
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["platform_obligations"], {"cpuid": 3})
            self.assertEqual(report["MissingBinaryBinding"], 4)
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertEqual(report["certificates"], 2)
            for n, row in enumerate(index[:3]):
                edge, = row["cfg"]
                self.assertEqual(edge["order"], "hwFence")
                self.assertEqual(edge["compiler_barrier"], n == 0)
                self.assertEqual(edge["response"], "external")
                self.assertEqual(edge["subleaf"], "incoming_ecx" if n == 1 else "operand")
                self.assertEqual(report["instructions"][row["instruction"]]["bytes"], "0fa2")
            self.assertEqual(report["instructions"][index[3]["instruction"]]["machine_lemma"],
                             "Solver.Isa.Serialization.mfenceSim")
            (ops, _), = D.project(full, D.lower(full))
            bad = work / "BadOpcode.lean"
            bad.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("0f31"), "badOpcode"))
            result = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)

        for change in (dict(result=None), dict(signature="i32"), dict(clobbers=[]),
                       dict(operands=["i32 %v", "i64 0"]), dict(operands=["i32 %v"]),
                       dict(constraints=full["constraints"].replace("0,2", "0,1"))):
            with self.assertRaises(ValueError):
                D.project(dict(full, **change), "unsupported")
        with self.assertRaises(ValueError):
            D.project(dict(partial, clobbers=["ebx", "edx"],
                           constraints="={ax},{ax},~{ebx},~{edx}"), "unsupported")
        self.assertFalse(D.project(dict(full, text="cpuid; nop"), "unsupported"))
        self.assertFalse(D.project(dict(full, triple="i386-unknown-linux-code16"), "target"))
        (ops, _), = D.project(fence, D.lower(fence))
        with self.assertRaises(ValueError):
            D.certificate(ops[0], bytes.fromhex("0faee8"), "wrongFence")

    def test_privilege_paths(self):
        save, invalidate = extract(r"""%f = call i64 asm sideeffect "# flags\0Apushf ; pop $0", "=r,~{memory}"()
  call void asm sideeffect "invlpg ($0)", "r,~{memory}"(ptr %p)""")
        for site, expected in ((save, "9c59"), (invalidate, "0f013e")):
            (ops, edge), = D.project(site, D.lower(site))
            self.assertTrue(edge["compiler_barrier"])
            self.assertEqual(D.encode(ops[0], "llvm-mc").hex(), expected)
            with self.assertRaises(ValueError):
                D.certificate(ops[0], b"\x90", "bad")
            for change in (dict(clobbers=[]), dict(flags=[]), dict(signature="i32"),
                           dict(constraints="r"), dict(operands=["i32 %v"])):
                with self.assertRaises(ValueError):
                    D.project(dict(site, **change), "unsupported")
            for text in (site["text"] + "; nop", "cli; " + site["text"], "pushfw ; pop $0",
                         "invlpg ($1)", "pushfq ; popq %rsp"):
                self.assertFalse(D.project(dict(site, text=text), "unsupported"))
        with tempfile.TemporaryDirectory() as work:
            report = D.discharge(map(json.dumps, [save, invalidate]), Path(work), "llvm-mc")
            self.assertEqual(report["coverage"]["LocallyCertified"], 2)
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertEqual(report["MissingBinaryBinding"], 2)

    def test_access_flag_alternatives(self):
        empty, = extract('call void asm sideeffect "", "~{memory}"()')
        body = r'.pushsection .variant, \22ax\22; stac; .popsection'
        rows = [dict(empty, text=body), dict(empty, text=body.replace("stac", "clac"))]
        for text in ("stac; clac", "stac; stac", "stac; nop", "stac; .byte 0"):
            with self.assertRaises(ValueError):
                D.project(dict(empty, text=body.replace("stac", text)), "alternatives")
        for change in (dict(flags=[]), dict(signature="i64"), dict(operands=["i32 %v"]),
                       dict(constraints="r,~{memory}"), dict(clobbers=[], constraints="")):
            with self.assertRaises(ValueError):
                D.project(dict(rows[0], **change), "alternatives")
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["platform_obligations"], {"stac": 1, "clac": 1})
            for row, encoding in zip(index, ("0f01cb", "0f01ca"), strict=True):
                skipped, active = row["cfg"]
                self.assertEqual(skipped["instructions"], [])
                self.assertTrue(skipped["compiler_barrier"] and active["compiler_barrier"])
                self.assertEqual(active["patch_selection"], "external")
                self.assertEqual(active["feature"], "SMAP")
                self.assertEqual(report["instructions"][active["instructions"][0]]["bytes"], encoding)
            case = D.Case("x86_64", "stac", kind="accessFlag")
            bad = work / "WrongFlag.lean"
            bad.write_text(D.PRELUDE + D.certificate(case, bytes.fromhex("0f01ca"), "wrongFlag"))
            result = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)

    def test_scalar_ports_and_swapgs(self):
        rows = extract(r"""%a = call i8 asm sideeffect "inb ${1:w}, ${0:b}", "={ax},N{dx}"(i16 255)
  %b = call i16 asm sideeffect "inw ${1:w}, ${0:w}", "={ax},N{dx}"(i16 256)
  %c = call i32 asm sideeffect "inl ${1:w}, $0", "={ax},{dx}"(i16 1)
  call void asm sideeffect "outb ${0:b}, ${1:w}", "{ax},N{dx}"(i8 %a, i16 0)
  call void asm sideeffect "outw ${0:w}, ${1:w}", "{ax},N{dx}"(i16 %b, i16 64)
  call void asm sideeffect "outl $0, ${1:w}", "{ax},N{dx},~{memory}"(i32 %v, i16 %b)
  call void asm sideeffect "swapgs", "~{memory}"()""")
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["platform_obligations"], {"portIO": 6, "swapgs": 1})
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertEqual(report["MissingBinaryBinding"], 7)
            self.assertEqual([report["instructions"][r["instruction"]]["bytes"] for r in index],
                             ["e4ff", "66ed", "ed", "e600", "66e740", "ef", "0f01f8"])
            for i, r in enumerate(index[:-1]):
                self.assertEqual(r["cfg"][0]["device_spec"], "external")
                self.assertEqual(r["cfg"][0]["compiler_barrier"], i == 5)
            (ops, _), = D.project(rows[0], "unsupported")
            bad = work / "WrongDirection.lean"
            bad.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("e6ff"), "wrongDirection"))
            result = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)

        for change in (dict(flags=[]), dict(result=None), dict(operands=["i32 %v"]),
                       dict(signature="i16"), dict(constraints="={ax},r"),
                       dict(text="inb ${1:w}, ${0:w}"), dict(text="inb ${0:b}, ${1:w}")):
            with self.assertRaises(ValueError):
                D.project(dict(rows[0], **change), "unsupported")
        for text in ("rep insb", "swapgs; cli", rows[0]["text"] + "; nop"):
            self.assertFalse(D.project(dict(rows[0], text=text), "unsupported"))
        with self.assertRaises(ValueError):
            D.project(dict(rows[-1], operands=["i32 %v"]), "unsupported")

    def test_barrier_requires_clobbers_only(self):
        barrier, = extract('call void asm sideeffect "", "~{memory},~{flags}"()')
        dependent, = extract('call void asm sideeffect "", "r,~{memory}"(i32 %v)')
        self.assertEqual(D.lower(barrier), D.BARRIER)
        self.assertEqual(D.lower(dependent), "empty-with-operands")
        self.assertEqual(D.lower(dict(barrier, successors=["%jump"])), "callbr")
        self.assertNotEqual(D.lower(dict(barrier, result="%v")), D.BARRIER)

    def test_literal_backslash_precedes_hex_escape(self):
        row, = extract(r'call void asm "a\\0Ab\0A\09\\reg", ""()')
        self.assertEqual(K.asm_text(row), "a\\0Ab\n\t\\reg")
        self.assertEqual(row["text"], r"a\\0Ab\0A\09\\reg")

    def test_unhandled_templates(self):
        for text in ("lock btl $1,$0", "lock addl $0,$1", "movl $1,$0; cli",
                     "movl $1,$0; nop", "movl $9,$0", "lock cmpxchg16b $0",
                     "rdmsr", "mov %cr4,$0", "sti", ".byte 0x90", "movl $1,$0 # comment"):
            row, = extract(f'call void asm "{text}", "=*m,r"(ptr %p, i32 %v)')
            with self.subTest(text=text):
                self.assertIsInstance(D.lower(row), str)
                self.assertNotEqual(D.lower(row), D.BARRIER)
        row, = extract('call void asm inteldialect "nop", ""()')
        self.assertEqual(D.lower(row), "dialect")
        self.assertEqual(D.lower(dict(row, flags=[], triple="riscv64")), "target")

    def test_rip_relative_lea(self):
        site, = extract('%a = call i64 asm "lea 0(%rip), $0", "=r,~{flags}"()')
        cases = [D.lower(dict(site, text=text)) for text in
                 ("lea 0(%rip), $0", "leaq -8(%rip), $0", "lea 24(%rip), ${0:q}")]
        self.assertEqual(cases[0], D.lower(dict(site, text="leaq (%rip), $0")))
        self.assertEqual(D.encode(cases[0], "llvm-mc").hex(), "488d0d00000000")
        entries = [(f"lea{i}", case, D.encode(case, "llvm-mc")) for i, case in enumerate(cases)]
        with tempfile.TemporaryDirectory() as tmp:
            D.check_shard(entries, Path(tmp) / "Lea.lean")
        for text in ("lea 2147483648(%rip), $0", "lea -2147483649(%rip), $0",
                     "lea 010(%rip), $0", "lea symbol(%rip), $0", "lea (%rip), $1",
                     "lea (%rip), ${0:k}", "lock leaq (%rip), $0", "lea (%rip), $0; nop"):
            with self.subTest(text=text):
                self.assertIsInstance(D.lower(dict(site, text=text)), str)
        for change in (dict(signature="i32"), dict(constraints="=m"), dict(operands=["i64 2"])):
            self.assertEqual(D.lower(dict(site, **change)), "operands")

    def test_site_monotonicity(self):
        def row(key, category, number=None):
            return json.dumps(dict(site_sha256=key, category=category, instruction=number))

        prior = [row("a", D.TCB), row("b", "x86lean", "insn0"), row("c", D.TCB)]
        current = [row("a", "x86lean", "insn0"), row("b", "x86lean", "insn1"), prior[2]]
        self.assertEqual(D.compare_mapping(prior, current),
                         {"previous": 2, "current": 1, "removed": 1})
        # Equal residual counts can conceal a newly unsupported instruction.
        with self.assertRaisesRegex(ValueError, "regression at row 2"):
            D.compare_mapping(prior, [current[0], row("b", D.TCB), prior[2]])
        for changed in (current[1:], current[:-1], current + current, current[::-1],
                        [row("a", "unknown"), *current[1:]]):
            with self.assertRaises(ValueError):
                D.compare_mapping(prior, changed)

    def test_control_and_platform_boundaries(self):
        row, = extract('call void asm sideeffect "call Entry_${0:c}", "i"(i32 8)')
        paths = D.project(row, "call")
        self.assertEqual(paths[0][1]["callee"], "Entry_8")
        self.assertEqual(paths[0][1]["continuation"], row["index"] + 1)
        for text in ("call *%rax", "call Other; ret", "call Entry_${1:c}"):
            with self.assertRaises((ValueError, IndexError)):
                D.project(dict(row, text=text), "call")
        jump = extract(X86)[9]
        for text in ("jmp ${1:l}", "jmp 9f", "jmp ${0:l}; ud2",
                     'jmp ${0:l}; .pushsection .variant,"ax"; .byte 0; .popsection'):
            with self.assertRaises(ValueError):
                D.project(dict(jump, text=text), "callbr")
        with self.assertRaises(ValueError):
            D.project(dict(jump, successors=["%only"]), "callbr")
        for text in ("sti; hlt", "cli; nop", "rdmsr", "mov %cr3, $0"):
            with self.assertRaises(ValueError):
                D.project(dict(extract(X86)[10], text=text), "cli")

    def test_all_paths_and_ledger(self):
        row, = extract('call void asm sideeffect "call Label", ""()')
        text = 'call Label; .pushsection .variant,"ax"; lfence; .popsection'
        call = dict(row, text=text)
        with self.assertRaises(ValueError):
            D.project(dict(row, text=text.replace("lfence", "unknown")), "alternatives")
        tied, = extract('%r = call i32 asm "", "=r,0"(i32 %v)')
        raw, = extract('call void asm sideeffect "wrmsr", "{cx},{ax},{dx}"(i32 1,i32 2,i32 3)')
        rows = [call, tied, raw, dict(row, text="ud2")]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            source = [json.dumps(r) + "\n" for r in rows]
            with (work / "map").open("w+") as mapping:
                report = D.discharge(source, work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["counts"][D.TCB], 0)
            self.assertEqual(report["callee_obligations"], {"Label": 1})
            self.assertEqual(len(index[0]["cfg"]), 2)
            self.assertTrue(index[1]["cfg"][0]["tied_output"])
            self.assertEqual(index[2]["cfg"][0]["exception_delivery"], "external")
            name = index[2]["instruction"]
            self.assertEqual(report["instructions"][name]["machine_effect"], name + "Machine")
            self.assertEqual(index[3]["cfg"][0]["trap"], "UD")
            prior = [json.dumps(dict(r, category=D.TCB)) for r in index] * 17
            words = []
            D.compare_mapping(prior, list(map(json.dumps, index)) * 17, words)
            self.assertEqual(words, [[2**64 - 1, 0], [15, 0]])
            D.check_masks(words, work)

    def test_reject_incomplete_or_mismatched_encoding(self):
        case = D.Case("x86_64", "nop", ".nop none")
        for result in ("[0x90]\n# encoding: [0x90]", "[A]", "[]"):
            with patch("subprocess.run") as run, self.assertRaises(ValueError):
                run.return_value.stdout = "# encoding: " + result
                D.encode(case, "llvm-mc")
        with self.assertRaisesRegex(ValueError, "round trip"):
            D.encode(D.Case("x86_64", "nop # extra"), "llvm-mc")

    def test_lean_rejects_wrong_segment_and_bad_word(self):
        gs = D.lower(extract(X86)[1])
        arm = D.lower(extract(ARM, "aarch64")[0])
        source = D.PRELUDE + D.certificate(gs, D.encode(gs, "llvm-mc"), "wrongSegment")
        source = source.replace("seg := some .gs", "seg := some .fs", 1)
        source += D.certificate(arm, bytes(4), "badWord")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Negative.lean"
            path.write_text(source)
            result = subprocess.run(["lake", "env", "lean", "-j2", path], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("wrongSegment", result.stdout)
            self.assertIn("badWord", result.stdout)

    def test_clang_templates(self):
        source = r'''
unsigned accumulate(unsigned x, unsigned y, unsigned *p) {
    unsigned tmp;
    __asm__("add %w0, %w1, %w2" : "=r"(tmp) : "r"(x), "r"(y));
    __asm__ volatile("ldaddal %w2, %w0, %1" : "=r"(x), "+Q"(*p) : "r"(tmp) : "memory");
    return x;
}
'''
        result = subprocess.run(["clang", "-target", "aarch64-linux-gnu", "-march=armv8.1-a+lse",
                                 "-S", "-emit-llvm", "-O2", "-x", "c", "-", "-o", "-"],
                                input=source, text=True, capture_output=True, check=True)
        fn, = K.iter_functions(result.stdout)
        add, lse = map(D.lower, K.asm_sites(fn))
        self.assertEqual(add.asm, "add w0, w1, w2")
        self.assertEqual(lse.asm, "ldaddal w2, w0, [x30]")
        self.assertEqual(lse.reason, "lse")

    def test_replay_keeps_build_dependencies_intact(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp)
            (p / "test.c").write_text('void test(void) { __asm__("nop"); }')
            (p / "test.d").write_text("unchanged")
            for flags in ("-Wp,-MMD,test.d", "-MMD -MF test.d -MT test.o"):
                cmd = f"clang {flags} -c -o test.o test.c"
                self.assertEqual(K.emit_ll(cmd, p, str(p / "out.ll")), (0, ""))
                self.assertEqual((p / "test.d").read_text(), "unchanged")
                self.assertFalse((p / "test.o").exists())
                self.assertIn('asm sideeffect "nop"', (p / "out.ll").read_text())


if __name__ == "__main__":
    unittest.main()
