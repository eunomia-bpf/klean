"""After lake build, run python3 -m unittest discover -s tests/extractor."""
from collections import Counter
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


class TagWordTest(unittest.TestCase):
    """Canonical decimal tags name the little-endian word `.long` emits."""

    def test_tag_word(self):
        import templates as T
        for text, expected in (("0", 0), ("20", 20), ("4294967295", 2**32 - 1)):
            self.assertEqual(T.tag_word(text), expected)
            self.assertEqual(int.from_bytes(
                expected.to_bytes(4, "little"), "little"), expected)
        for text in ("020", "00", "01", "4294967296", "-1", "0x10", "1_0", "", " 20"):
            self.assertIsNone(T.tag_word(text))

    def test_matchers_reject_leading_zero_and_overflow(self):
        import templates as T
        local = ('1: mov $1, $0\n2:\n.pushsection .fixups, "aM", @progbits, 12\n'
                 '.balign 4\n.long (1b) - .\n.long (2b) - .\n@TAG@\n.popsection')
        relative = ('7: movq $1, $0\n.pushsection .fixups, "aM", @progbits, 12\n'
                    '.balign 4\n.long (7b) - .\n.long (${2:l}) - .\n@TAG@\n.popsection')
        for tag in (".long 0", ".long 20", ".long 4294967295"):
            self.assertIsNotNone(T.local_fixup(local.replace("@TAG@", tag)))
            self.assertIsNotNone(T.relative_fixup(relative.replace("@TAG@", tag)))
        for tag in (".long 020", ".long 4294967296", ".long -1", ".long 0x10"):
            self.assertIsNone(T.local_fixup(local.replace("@TAG@", tag)))
            self.assertIsNone(T.relative_fixup(relative.replace("@TAG@", tag)))


class XaddAliasTest(unittest.TestCase):
    """A source register that also forms the xadd destination address must
    fail closed: the generated effect writes the source before computing the
    address, so the store would land at the updated address. The vendored
    model has the same ordering, which is why LockedAtomic.supported
    excludes the aliased form (#1256)."""

    def test_aliased_xadd_rejected(self):
        # `lock xaddq %rsi, (%rsi)`: the source register is the base.
        dst = D.memory("rsi", 0, "", True)
        src = D.register("si", "q", 3)
        with self.assertRaises(D.Unsupported):
            D.effect("xadd", ".q", dst, src)

    def test_aliased_xadd_index_rejected(self):
        # Index form: the source register is the index.
        dst = D.Operand("(%rsi,%rsi,1)", "(.mem {base := some .rsi, index := some .rsi, scale := .s1, lock := true})", D.MEM_VALUE, address=256, ea="{base := some .rsi, index := some .rsi, scale := .s1, lock := true}")
        src = D.register("si", "q", 3)
        with self.assertRaises(D.Unsupported):
            D.effect("xadd", ".q", dst, src)

    def test_non_aliased_xadd_kept(self):
        # `lock xaddq %rcx, (%rsi)`: the source does not form the address.
        dst = D.memory("rsi", 0, "", True)
        src = D.register("cx", "q", 3)
        law = D.effect("xadd", ".q", dst, src)
        self.assertIn("(u.setReg z .rcx a).writeOperand z nr d (Value.trunc z (a + b))", law)

    def test_aliased_xchg_kept(self):
        # xchg writes the destination from the pre-state value too, but its
        # effect only reads the destination before writing either operand;
        # the alias guard is specific to xadd.
        dst = D.memory("rsi", 0, "", True)
        src = D.register("si", "q", 3)
        law = D.effect("xchg", ".q", dst, src)
        self.assertIn("u.writeOperand z nr d b", law)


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
            direct = {1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 17, 18}
            self.assertEqual(data["coverage"]["ConditionallyMachineVerified"], 1 + len(direct))
            self.assertEqual(data["machine"]["residual"], ["binaryBinding"])
            self.assertEqual(data["machine"]["barriers"], {mapped[0]["machine_effect"]: 1})
            self.assertEqual({i for i, row in enumerate(mapped) if "machine_effect" in row},
                             direct | {0})
            for i in direct:
                name = mapped[i]["instruction"]
                self.assertEqual(mapped[i]["machine_effect"], name + "Machine")
                self.assertEqual(data["instructions"][name]["machine_effect"], name + "Machine")
            self.assertEqual(data["machine"]["by_instruction"][mapped[2]["instruction"]], 2)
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

    def test_implicit_cmpxchg(self):
        template = ('%r = call i32 asm sideeffect "lock ; cmpxchg $3, $1", '
                    '"={ax},=*m,{ax},r,~{memory},~{dirflag},~{fpsr},~{flags}"'
                    '(ptr elementtype(i32) %p, i32 1, i32 -1)')
        rows = [extract(template.replace("i32", ty))[0] for ty in ("i8", "i16", "i32", "i64")]
        first = rows[2]
        rows += extract(template.replace("lock ;", "lock").replace("i32 1", "i32 %v"))
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], len(rows))
            self.assertEqual(report["coverage"]["ClosedForProperty"], 0)
            self.assertEqual(report["machine"]["residual"], ["binaryBinding"])
            self.assertEqual(index[2]["instruction"], index[4]["instruction"])
            source = (work / "Asm0.lean").read_text()
            encodings = ("f0400fb03e", "66f00fb13e", "f00fb13e", "f0480fb13e")
            for row, size, data in zip(index[:4], "bwdq", encodings, strict=True):
                self.assertEqual(row["binary_binding"], "MissingBinaryBinding")
                proof = report["instructions"][row["instruction"]]
                self.assertEqual(proof["bytes"], data)
                self.assertEqual(proof["machine_lemma"], "Solver.Certificate.LockCmpxchg.replay")
                source += f"""
example (selectKey : EnvSpec.Asm.Key → Bool) :
    Solver.Certificate.LockCmpxchg.Receipt .{size} .rsi .rdi {len(data)//2} selectKey :=
  ({row["machine_effect"]} selectKey).2
"""
            subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                           cwd=ROOT, input=source, text=True, check=True)
            with patch.object(sys, "path", [str(ROOT / "usecases/linux/scripts"), *sys.path]):
                import cache
                import instructions
            name, case = instructions.direct(first, index[2])
            report["instructions"][name]["machine_lemma"] = "Solver.EndToEnd.Instruction.replay"
            with self.assertRaisesRegex(ValueError, "CMPXCHG receipt mismatch"):
                instructions.replay({name: case}, Counter({name: 2}), report, work / "lock", cache)

        addr, old, new = first["operands"]
        cs = first["constraints"]
        bad = [dict(first, text=t) for t in ("cmpxchg $3,$1", "lock cmpxchg $2,$1", "lock cmpxchg $1,$3",
                                             "lock cmpxchg $3,$1; nop", "lock cmpxchg $3,$1\nnop")]
        bad += [dict(first, operands=ops) for ops in (
            [addr, old], [addr, old, new, old], [addr, "i16 1", new], [addr, old, "i8 1"],
            [addr.replace("i32", "i64"), old, new], ["ptr %p", old, new],
            ["ptr elementtype(i32) getelementptr (i32, ptr @p, i64 1)", old, new],
            [addr, "i32 poison", new], [addr, old, "i32 undef"], [addr, old, "i32 4294967296"])]
        bad += [dict(first, **change) for change in (
            dict(signature="i64"), dict(signature="ptr"), dict(result=None), dict(callbr=True),
            dict(triple="x86_64-linux-gnux32"), dict(flags=["inteldialect"]), dict(flags=["unwind"]),
            dict(constraints=cs.replace("{ax},r", "r,{ax}")), dict(constraints=cs.replace("=*m", "=r")),
            dict(constraints=cs.replace(",~{memory}", ""), clobbers=first["clobbers"][1:]),
            dict(clobbers=[]), dict(constraints=cs + ",~{flags}", clobbers=first["clobbers"] + ["flags"]))]
        bad += [dict(rows[0], operands=rows[0]["operands"][:2] + [value]) for value in ("i8 -129", "i8 256")]
        with tempfile.TemporaryDirectory() as tmp:
            report = D.discharge(map(json.dumps, bad), Path(tmp), "llvm-mc")
            self.assertEqual(report["counts"]["PrivAsmTCB"], len(bad))

    def test_byte_conditions(self):
        template = ('%r = call i8 asm sideeffect "testb $2,$1", '
                    '"={@ccnz},*m,i,~{memory},~{dirflag},~{fpsr},~{flags}"(ptr elementtype(i8) %p, i32 128)')
        first, = extract(template)
        rows = [first, *extract(template.replace("@ccnz", "@ccz"))]
        rows += [extract(template.replace("128", str(v)))[0] for v in (0, 3, 255)]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], len(rows))
            self.assertEqual(report["coverage"]["ClosedForProperty"], 0)
            self.assertEqual(report["machine"]["residual"], ["binaryBinding"])
            self.assertNotEqual(index[0]["instruction"], index[1]["instruction"])
            for i, (row, mask) in enumerate(zip(index, (128, 128, 0, 3, 255), strict=True)):
                self.assertEqual(row["binary_binding"], "MissingBinaryBinding")
                self.assertTrue(row["compiler_barrier"])
                proof = report["instructions"][row["instruction"]]
                self.assertEqual(proof["bytes"], f"f606{mask:02x}")
                self.assertEqual(proof["condition"], "z" if i == 1 else "nz")
                self.assertEqual(proof["machine_effect"], row["machine_effect"])
                self.assertEqual(proof["machine_lemma"], "Solver.Certificate.TestByte.replay")
            # Check both theorem types even though the machine code is identical.
            source = (work / "Asm0.lean").read_text()
            for row, nz in zip(index[:2], ("true", "false"), strict=True):
                source += f"""
example (selectKey : EnvSpec.Asm.Key → Bool) :
    Solver.Certificate.TestByte.Receipt [0xf6, 6, 128] .rsi 0 128 {nz} selectKey :=
  {row["machine_effect"]} selectKey
"""
            subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                           cwd=ROOT, input=source, text=True, check=True)
            with patch.object(sys, "path", [str(ROOT / "usecases/linux/scripts"), *sys.path]):
                import cache
                import instructions
            name, case = instructions.direct(first, index[0])
            report["instructions"][name]["condition"] = "z"
            with self.assertRaisesRegex(ValueError, "TEST condition mismatch"):
                instructions.replay({name: case}, Counter([name]), report, work / "lock", cache)
            # Good opcode and address, but the opposite end of the signed byte range.
            wrong = D.PRELUDE + D.certificate(case, bytes.fromhex("f6067f"), "wrongMask")
            result = subprocess.run(["lake", "env", "lean", "-j2", "--stdin"], cwd=ROOT,
                                    text=True, input=wrong, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("wrongMaskBytes", result.stdout)

        rejected = []
        for change in (dict(text="testb $1,$2"), dict(text="testw $2,$1"), dict(callbr=True),
                       dict(text="lock; testb $2,$1"), dict(text="testb $2,$1; nop"),
                       dict(signature="i32"), dict(result=None), dict(flags=["inteldialect"]),
                       dict(constraints=first["constraints"].replace("@ccnz", "@ccc")),
                       dict(constraints=first["constraints"].replace("*m,i", "i,*m")),
                       dict(clobbers=[]), dict(triple="x86_64-unknown-linux-gnux32"),
                       dict(operands=["ptr elementtype(i16) %p", "i32 1"]),
                       *(dict(operands=[first["operands"][0], "i32 " + v]) for v in ("-1", "256", "%v"))):
            site = dict(first, **change)
            self.assertIsInstance(D.lower(site), str, change)
            rejected.append(site)
        with tempfile.TemporaryDirectory() as tmp:
            report = D.discharge(map(json.dumps, rejected), Path(tmp), "llvm-mc")
            self.assertEqual(report["counts"]["PrivAsmTCB"], len(rejected))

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

    def test_halt_and_interrupt_shadow(self):
        rows = extract(r'''call void asm sideeffect "hlt", ""()
  call void asm sideeffect "sti; hlt", "~{memory}"()
  call void asm sideeffect "sti\0Ahlt", ""()''')
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "index").open("w+") as index:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", index)
                index.seek(0)
                mapped = list(map(json.loads, index))
        self.assertEqual(report["platform_obligations"], {"hlt": 1, "stiHlt": 2})
        self.assertEqual(report["residual_debt"], {})
        self.assertEqual(report["MissingBinaryBinding"], 3)
        self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
        self.assertEqual([row["compiler_barrier"] for row in mapped], [False, True, False])
        for row, code in zip(mapped, ("f4", "fbf4", "fbf4"), strict=True):
            self.assertEqual(row["cfg"][0]["wake"], "external")
            self.assertEqual(report["instructions"][row["instruction"]]["bytes"], code)
        for change in (dict(operands=["i32 %v"]), dict(result="%r"), dict(flags=[]),
                       dict(constraints=""), dict(signature="i64")):
            with self.assertRaises(ValueError):
                D.project(dict(rows[1], **change), "sti")
        for text in ("hlt; sti", "sti; nop; hlt", "sti; mwait"):
            with self.assertRaises(ValueError):
                D.project(dict(rows[1], text=text), "sti")
        (single, _), = D.project(dict(rows[1], text="sti # hlt"), "sti")
        self.assertEqual(single[0].asm, "sti")
        (ops, _), = D.project(rows[1], "sti")
        with self.assertRaises(ValueError):
            D.certificate(ops[0], bytes.fromhex("f4fb"), "bad")

    def test_arithmetic_sequences(self):
        rows = extract(r"""%a = call i64 asm "addq $1,$0; adcq $$0,$0", "=r,r,0,~{memory}"(i64 1, i64 -1)
  %b = call i32 asm "xorl $1,$0; subl $$127,$0; orl $$128,$0", "=r,r,0"(i32 %v, i32 0)""")
        wide, narrow = rows
        bad = [dict(wide, constraints="=r,r,r,~{memory}"),
               dict(wide, text=wide["text"] + "; nop"),
               dict(wide, text=wide["text"].replace("adcq", "adcl")),
               dict(wide, operands=["i64 1", "i32 2"]),
               dict(wide, clobbers=[]),
               dict(narrow, text=narrow["text"].replace("$$128", "$$2147483648"))]
        with tempfile.TemporaryDirectory() as tmp:
            report = D.discharge(map(json.dumps, rows + bad), Path(tmp), "llvm-mc")
        self.assertEqual(report["x86_groups"], {"arithmetic": 2})
        self.assertEqual(report["residual_debt"], {"IsaContractDebt": len(bad)})
        self.assertEqual([e["bytes"] for e in report["instructions"].values()],
                         ["4801d14883d100", "31d183e97f81c980000000"])
        (_, edge), = D.project(wide, D.lower(wide))
        self.assertTrue(edge["compiler_barrier"])
        self.assertEqual(edge["register_binding"], "external")

    def test_literal_expansions(self):
        rows = extract(r"""%a = call i32 asm "mov $$~0x1234, $0\0A\09not $0", "=&r,~{memory}"()
  %b = call i64 asm "movabsq $$~0, $0; negq $0", "=r,~{flags}"()
  %c = call i32 asm "movl $$42, $0; incl $0", "=r,~{cc}"()
  %d = call i64 asm "movabsq $$42, $0; dec $0", "=r,~{cc}"()""")
        a, b, c, d = rows
        bad = [dict(a, text=a["text"] + "; nop"), dict(a, operands=["i32 0"]),
               dict(b, text=b["text"].replace("movabsq", "movq")),
               dict(a, text=a["text"].replace("not $0", "not $1")),
               dict(c, clobbers=[], constraints="=r"), dict(d, signature="i32"),
               dict(a, text=a["text"].replace("0x1234", "0x100000000")),
               dict(a, constraints="=r"), dict(b, text=b["text"].replace("negq", "negl"))]
        with tempfile.TemporaryDirectory() as tmp:
            report = D.discharge(map(json.dumps, rows + bad), Path(tmp), "llvm-mc")
        self.assertEqual(report["x86_groups"], {"literal": len(rows)})
        self.assertEqual(report["residual_debt"], {"IsaContractDebt": len(bad)})
        self.assertEqual([e["bytes"] for e in report["instructions"].values()],
                         ["b9cbedfffff7d1", "48b9ffffffffffffffff48f7d9",
                          "b92a000000ffc1", "48b92a0000000000000048ffc9"])
        (_, edge), = D.project(a, D.lower(a))
        self.assertTrue(edge["compiler_barrier"])
        self.assertEqual(edge["register_binding"], "external")

    def test_compare_pairs(self):
        rows = extract(r"""%a = call i64 asm "cmp $2,$1; cmove $3,$0", "=r,r,re,r,0,~{cc}"(i64 8, i64 8, i64 3, i64 9)
  %b = call ptr asm "cmp $1,$0; cmova $1,$0", "=r,r,0,~{flags}"(i64 4, ptr %p)
  %c = call i64 asm sideeffect "cmp $1,$2; sbb $0,$0", "=r,ir,r,~{cc},~{memory}"(i32 1, i32 %v)
  %d = call i64 asm "cmp $1,$2; sbb $0,$0", "=r,ir,r,~{cc}"(i64 %a, i64 %c)""")
        eq, above, mask, wide = rows
        bad = [dict(eq, constraints=eq["constraints"].replace(",0,", ",r,")),
               dict(above, operands=["i32 4", "ptr %p"]),
               dict(mask, operands=["i32 1", "i64 2"]),
               dict(mask, clobbers=["cc"]),
               dict(mask, text=mask["text"].replace("sbb $0", "sbb $1")),
               dict(wide, signature="i32"),
               dict(wide, text=wide["text"] + "; nop")]
        with tempfile.TemporaryDirectory() as tmp:
            report = D.discharge(map(json.dumps, rows + bad), Path(tmp), "llvm-mc")
        self.assertEqual(report["x86_groups"], {"compare": 4})
        self.assertEqual(report["residual_debt"], {"IsaContractDebt": len(bad)})
        self.assertEqual(report["MissingBinaryBinding"], len(rows + bad))
        self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
        self.assertEqual([e["bytes"] for e in report["instructions"].values()],
                         ["4839da480f44cf", "4839d1480f47ca", "39d34819c9", "4839d34819c9"])
        (_, edge), = D.project(mask, D.lower(mask))
        self.assertTrue(edge["compiler_barrier"])
        self.assertEqual(edge["register_binding"], "external")

    def test_double_width_arithmetic(self):
        rows = extract(r"""%a = call { i64, i64 } asm "mulq $2", "={ax},={dx},rm,0,~{flags}"(i64 7, i64 11)
  %b = call { i32, i32 } asm "imull $2", "={ax},={dx},r,0,~{cc}"(i32 %v, i32 -1)
  %c = call { i64, i64 } asm "divq $2", "={ax},={dx},rm,0,1,~{flags},~{memory}"(i64 0, i64 5, i64 0)
  %d = call { i32, i32 } asm "idivl $2", "={ax},={dx},r,0,1,~{cc}"(i32 -1, i32 %v, i32 -1)""")
        mul, _, div, _ = rows
        bad = [dict(div, constraints=div["constraints"].replace("0,1", "1,0")),
               dict(div, signature="i64"), dict(div, clobbers=["flags"]),
               dict(div, text="divl $2"), dict(div, text="divq $1"),
               dict(mul, operands=["i32 7", "i64 11"]),
               dict(mul, constraints=mul["constraints"].replace("rm", "*m")),
               dict(mul, text="mulq $2; nop")]
        with tempfile.TemporaryDirectory() as tmp:
            report = D.discharge(map(json.dumps, rows + bad), Path(tmp), "llvm-mc")
        self.assertEqual(report["x86_groups"], {"wide": 4})
        self.assertEqual(report["residual_debt"], {"IsaContractDebt": len(bad)})
        self.assertEqual([e["bytes"] for e in report["instructions"].values()],
                         ["48f7e1", "f7e9", "48f7f1", "f7f9"])
        (_, edge), = D.project(div, D.lower(div))
        self.assertEqual(edge["memory_alternative"], "external")
        self.assertEqual(edge["fault"], "DE")
        self.assertTrue(edge["compiler_barrier"])
        self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)

    def test_broadcast_translation(self):
        launch, sync = extract("""call void asm sideeffect ".byte 0x0f,0x01,0xfe", "{ax},{cx},{dx}"(i64 0, i32 %v, i32 0)
  call void asm sideeffect "tlbsync", "~{memory}"()""")
        invalid = [dict(launch, operands=["i32 0", "i32 %v", "i32 0"]),
                   dict(launch, constraints="{ax},{dx},{cx}"),
                   dict(launch, text="invlpgb; tlbsync"),
                   dict(sync, text=".byte 0xf, 0x1, 0xff, 0x90"),
                   dict(sync, flags=[]), dict(sync, operands=["i32 0"])]
        rows = [launch, sync, dict(launch, text="invlpgb"),
                dict(sync, text=".byte 0xf, 0x1, 0xff"), *invalid]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["certificates"], 2)
            self.assertEqual(report["platform_obligations"], {"invlpgb": 2, "tlbsync": 2})
            self.assertEqual(report["coverage"]["LocallyCertified"], 4)
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertEqual(report["MissingBinaryBinding"], len(rows))
            self.assertTrue(all(r["category"] == D.TCB for r in index[4:]))
            self.assertEqual(index[4]["debt"], "MissingPrivilegeSemantics")
            for row, code, marker in zip(index[:4], ["0f01fe", "0f01ff"] * 2, [False, True] * 2):
                proof = report["instructions"][row["instruction"]]
                self.assertEqual(proof["bytes"], code)
                self.assertEqual(proof["machine_lemma"], "Solver.Isa.Broadcast.effect")
                edge, = row["cfg"]
                self.assertEqual(edge["compiler_barrier"], marker)
                self.assertEqual(edge["completion"], "issuer" if marker else "asynchronous")

    def test_protection_key_registers(self):
        read, write = extract(r"""%a = call { i32, i32 } asm sideeffect "rdpkru", "={ax},={dx},{cx}"(i32 0)
  call void asm sideeffect "wrpkru", "{ax},{cx},{dx},~{memory}"(i32 %v, i32 0, i32 0)""")
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, [read, write]), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["platform_obligations"], {"rdpkru": 1, "wrpkru": 1})
            self.assertEqual(report["coverage"]["LocallyCertified"], 2)
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertEqual(report["MissingBinaryBinding"], 2)
            for row, enc, marker in zip(index, ["0f01ee", "0f01ef"], [False, True], strict=True):
                record = report["instructions"][row["instruction"]]
                self.assertEqual(record["bytes"], enc)
                self.assertEqual(record["machine_lemma"], "Solver.Isa.ProtectionKey.effect")
                edge, = row["cfg"]
                self.assertEqual(edge["compiler_barrier"], marker)
                self.assertEqual(edge["requires"], "CR4.PKE")
                self.assertEqual(edge["exception_delivery"], "external")
                self.assertEqual(edge["register_binding"], "external")
            (ops, _), = D.project(read, D.lower(read))
            bad = work / "WrongKey.lean"
            bad.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("0f01ef"), "wrongKey"))
            result = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)

        for change in (dict(result=None), dict(flags=[]), dict(signature="i32"),
                       dict(operands=["i32 1"]), dict(constraints="={dx},={ax},{cx}")):
            with self.assertRaises(ValueError):
                D.project(dict(read, **change), "unsupported")
        for args in (["i32 3"], ["i64 %v", "i32 0", "i32 0"], ["i32 %v", "i32 1", "i32 0"],
                     ["i32 %v", "i32 0", "i32 1"], ["i32 %v", "i32 0", "i32 %v"]):
            with self.assertRaises(ValueError):
                D.project(dict(write, operands=args), "unsupported")
        for text in ("wrpkru; nop", "rdpkru; wrpkru", ".byte 0x0f, 0x01, 0xfe"):
            self.assertFalse(D.project(dict(write, text=text), "unsupported"))

    def test_counter_paths(self):
        rows = extract(r"""%a = call { i64, i64 } asm sideeffect "rdtsc", "={ax},={dx}"()
  %b = call { i32, i32 } asm sideeffect "rdpmc", "={ax},={dx},{cx}"(i32 %v)
  %c = call { i64, i64 } asm sideeffect "rdtsc; .pushsection .fast,\22ax\22; lfence; rdtsc; .popsection; .pushsection .aux,\22ax\22; rdtscp; .popsection", "={ax},={dx},~{ecx},~{memory}"()""")
        tsc, pmc, alt = rows
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["platform_obligations"], {"timestamp": 2, "rdpmc": 1})
            self.assertEqual(report["certificates"], 4)
            self.assertEqual(report["MissingBinaryBinding"], 3)
            paths = index[2]["cfg"]
            self.assertEqual([edge["operations"] for edge in paths],
                             [["rdtsc"], ["lfence", "rdtsc"], ["rdtscp"]])
            self.assertTrue(all(e["compiler_barrier"] and e["selection"] == "external" for e in paths))
            self.assertFalse(index[0]["compiler_barrier"])
            self.assertEqual([report["instructions"][e["instructions"][0]]["bytes"] for e in paths],
                             ["0f31", "0faee80f31", "0f01f9"])
            ops, _ = D.project(alt, "alternatives")[1]
            bad = work / "Reversed.lean"
            bad.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("0f310faee8"), "reversed"))
            result = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)

        call, = extract('call void asm sideeffect "call rdtsc", ""()')
        self.assertEqual(D.project(call, D.lower(call))[0][1]["callee"], "rdtsc")
        for row in (dict(tsc, text="rdtscp"), dict(tsc, text="rdtsc; nop"),
                    dict(tsc, constraints="={dx},={ax}"), dict(tsc, signature="{ i32, i64 }"),
                    dict(pmc, operands=["i64 1"]), dict(pmc, operands=[]),
                    dict(alt, text=alt["text"].replace("rdtscp", "rdpmc")),
                    dict(alt, text=alt["text"].replace("lfence", "mfence")),
                    dict(alt, text=alt["text"].replace("rdtscp", ""))):
            with self.assertRaises(ValueError):
                D.project(row, D.lower(row))

    def test_msr_status_paths(self):
        read, write = extract(r'''%a = call { i32, i64, i64 } asm sideeffect "1: rdmsr ; xor $0,$0\0A2:", "=r,={ax},={dx},{cx},~{flags}"(i32 %v)
  %b = call i32 asm sideeffect "wrmsr\0Axorl $0, $0", "={ax},{cx},0,{dx},~{memory},~{cc}"(i32 3, i32 %v, i32 4)''')
        table = r'''
.pushsection .records, "aM", @progbits, 12
.balign 4
.long (1b) - .
.long (2b) - .
.macro record reg:req kind:req
.set .Lindex, 0
.irp r,eax,ebx,esi
.ifc \reg, %\r
.long \kind + (.Lindex << 8)
.endif
.set .Lindex, .Lindex+1
.endr
.endm
record reg=$0, kind=3
.purgem record
.popsection'''
        tagged = dict(read, text=read["text"] + table)
        invalid = [dict(read, result=None), dict(write, flags=[]),
                   dict(write, operands=["i32 1", "i32 2", "i64 3"]),
                   dict(write, constraints=write["constraints"].replace(",0,", ",1,")),
                   dict(read, signature="{ i64, i64, i64 }"),
                   dict(read, text=read["text"].replace("xor $0,$0", "xor $1,$0")),
                   dict(read, text=read["text"] + " nop")]
        for change in (table.replace('"aM"', '"ax"'), table + "\ncli",
                       table.replace(".endr", ".endr\n.text"), table.replace(".endif", ""),
                       table.replace(".long", ".byte"), table.replace(".endm", "nop\n.endm")):
            invalid.append(dict(read, text=read["text"] + change))
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "index").open("w+") as mapping:
                report = D.discharge(map(json.dumps, [tagged, write, read] + invalid),
                                     work, "llvm-mc", mapping)
                mapping.seek(0)
                rows = list(map(json.loads, mapping))
            self.assertEqual(report["certificates"], 2)
            self.assertEqual(report["coverage"]["LocallyCertified"], 3)
            self.assertEqual(report["platform_obligations"], {"msrStatus": 3})
            self.assertEqual(report["MissingBinaryBinding"], len(rows))
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertEqual(report["coverage"]["ClosedForProperty"], 0)
            self.assertTrue(all(row["category"] == D.TCB for row in rows[3:]))
            self.assertEqual(rows[0]["instruction"], rows[2]["instruction"])
            for row, data, barrier in zip(rows, ("0f3231f6", "0f3031c0"), (False, True)):
                self.assertEqual(report["instructions"][row["instruction"]]["bytes"], data)
                edge, = row["cfg"]
                self.assertEqual(edge["exception_fixup"], "external")
                self.assertEqual(edge["compiler_barrier"], barrier)
                self.assertEqual(edge["fault"], "GP(0)")
            (ops, _), = D.project(read, D.lower(read))
            bad = work / "BadStatus.lean"
            bad.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("0f3231c0"), "alias"))
            result = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)

    def test_debug_register_transfers(self):
        read, write = extract("""%a = call i64 asm "mov %db2, $0", "=r,~{flags}"()
  call void asm sideeffect "movq $0, %dr7", "r,~{flags},~{memory}"(i64 %a)""")
        invalid = [dict(read, text=text) for text in
                   ("mov %db4, $0", "mov %dr5, $0", "mov %dr8, $0", "mov %dr2, $0; nop",
                    "movl %db2, $0", "mov %db2, $1")]
        invalid += [dict(read, result=None), dict(read, signature="i32"),
                    dict(read, constraints="=r", clobbers=[]), dict(write, flags=[]),
                    dict(write, operands=["i32 %v"]), dict(write, constraints="r,~{flags}"),
                    dict(write, triple="i386-linux-gnu")]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, [read, write, *invalid]), work, "llvm-mc", mapping)
                mapping.seek(0)
                a, b, *rest = map(json.loads, mapping)
            self.assertEqual(report["platform_obligations"], {"readDR": 1, "writeDR": 1})
            self.assertEqual(report["residual_debt"], {"MissingPrivilegeSemantics": len(invalid)})
            self.assertTrue(all(row["category"] == D.TCB for row in rest))
            self.assertEqual(report["MissingBinaryBinding"], len(invalid) + 2)
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertFalse(a["cfg"][0]["compiler_barrier"])
            self.assertTrue(b["cfg"][0]["compiler_barrier"])
            self.assertEqual(b["cfg"][0]["write_readback"], "external")
            for row, expected in [(a, "0f21d1"), (b, "0f23f9")]:
                self.assertEqual(report["instructions"][row["instruction"]]["bytes"], expected)
            (ops, _), = D.project(read, D.lower(read))
            bad = work / "WrongDirection.lean"
            bad.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("0f23d1"), "wrong"))
            result = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)

    def test_fault_access_local_fixup(self):
        head = (r'\0A2:\0A .pushsection .fixups, \22aM\22, @progbits, 12\0A .balign 4'
                r'\0A .long (1b) - .\0A .long (2b) - .\0A')
        def error(slot):
            return (r'.macro reg_tag type:req reg:req\0A.set .Lfound, 0\0A'
                    r'.irp rs,eax,ecx\0A.ifc \5Creg, %\5Crs\0A.long \5Ctype\0A'
                    r'.endif\0A.endr\0A.endm\0A'
                    rf'reg_tag reg=${slot}, type=(17 $| ((-14) << 16)) \0A'
                    r'.purgem reg_tag\0A .popsection\0A')
        def row(insn, table, cs, ty, args):
            site, = extract(f'%x = call {ty} asm sideeffect "1:\\09{insn}{head}{table}", '
                            f'"{cs}"({args})')
            return site
        ptr = "ptr elementtype(i32) %p"
        load = row("mov $1, $0", r".long 20\0A .popsection\0A", "=r,*m", "i64",
                   "ptr elementtype(i64) %p")
        swap = [row(f"{op} $0, $2", error(1), "=r,=r,=*m,0,1,*m", "{ i32, i32 }",
                    f"{ptr}, i32 %v, i32 0, {ptr}") for op in ("xchgl", "lock xaddl")]
        cas = row("lock cmpxchgl $3, $2", error(0), "=r,={ax},=*m,r,1,0,*m", "{ i32, i32 }",
                  f"{ptr}, i32 %n, i32 %o, i32 0, {ptr}")
        invalid = [
            dict(load, text=load["text"].replace("(2b)", "(1b)")),
            dict(load, text=load["text"].replace("2:", "nop\n2:")),
            dict(load, text=load["text"] + "nop\n"),
            dict(load, flags=[]),
            dict(load, constraints="=r,m"),
            dict(swap[0], text=swap[0]["text"].replace("reg=$1", "reg=$0")),
            dict(swap[0], text=swap[0]["text"].replace("xchgl", "addl")),
            dict(swap[1], text=swap[1]["text"].replace("lock ", "")),
            dict(cas, text=cas["text"].replace("$3, $2", "$1, $2")),
            dict(cas, operands=cas["operands"][:-1] + ["ptr elementtype(i32) %q"]),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, [load, *swap, cas, *invalid]), work,
                                     "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["platform_obligations"], {"faultMove": 1, "faultUpdate": 3})
            self.assertTrue(all(row["category"] == D.TCB for row in index[4:]))
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            edges = [row["cfg"][0] for row in index[:4]]
            self.assertEqual([e["access"] for e in edges], ["load", "update", "update", "update"])
            self.assertEqual([e["tag"] for e in edges], [20] + ["17 | ((-14) << 16)"] * 3)
            self.assertEqual([e.get("error_operand") for e in edges], [None, 1, 1, 0])
            self.assertEqual([report["instructions"][row["instruction"]]["bytes"]
                              for row in index[:4]],
                             ["488b0e", "870e", "f00fc10e", "f00fb10e"])

    def test_fault_move_callbr(self):
        metadata = (r'\0A.pushsection .fixups, \22aM\22, @progbits, 12\0A.balign 4'
                    r'\0A.long (7b) - .\0A.long (${2:l}) - .\0A.long 17\0A.popsection')
        rows = []
        for suffix, width in zip("bwlq", (8, 16, 32, 64)):
            reg = "q" if width == 8 else "r"
            inp = ("e" if width == 64 else "i") + reg
            for load in (True, False):
                head = f"%x = callbr i{width}" if load else "callbr void"
                body = "$1,$0" if load else "$0,$1"
                cs = f"={reg},*m,!i" if load else f"{inp},*m,!i,~{{memory}}"
                args = ("" if load else f"i{width} 0, ") + "ptr elementtype(i8) %p"
                row, = extract(f'{head} asm sideeffect "7: mov{suffix} {body}{metadata}", '
                               f'"{cs}"({args}) to label %ok [label %recover]')
                rows.append(row)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["platform_obligations"], {"faultMove": 8})
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertEqual(report["MissingBinaryBinding"], 8)
            for i, row in enumerate(index):
                edge, = row["cfg"]
                self.assertEqual(edge["width_bytes"], 1 << (i // 2))
                self.assertEqual(edge["access"], "store" if i % 2 else "load")
                self.assertEqual(edge["compiler_barrier"], bool(i % 2))
                self.assertEqual(edge["successors"], row["llvm_successors"])
                self.assertEqual((edge["fallthrough"], edge["fixup"]), ("%ok", "%recover"))
                self.assertEqual((edge["section"], edge["tag"]), (".fixups", 17))
                self.assertEqual(edge["recovery"], "external")
            (ops, _), = D.project(rows[0], "callbr")
            bad = work / "WrongMove.lean"
            bad.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("880e"), "wrongMove"))
            result = subprocess.run(["lake", "env", "lean", bad], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)

        load, store = rows[-2:]
        changes = [dict(successors=["%ok", "%ok"]), dict(successors=["%ok"]),
                   dict(result=None), dict(signature="i32"), dict(clobbers=["memory"]),
                   dict(constraints="=r,r,!i"), dict(operands=["ptr %p"]), dict(flags=[])]
        for before, after in (("7b", "8b"), ("2:l", "1:l"), ("$1,$0", "$0,$1"),
                              ("aM", "ax"), ("movq", "movl"), ("7:", "nop; 7:"),
                              (".popsection", ".popsection; cli")):
            changes.append(dict(text=load["text"].replace(before, after)))
        for change in changes:
            with self.subTest(change=change), self.assertRaises(ValueError):
                D.project(dict(load, **change), "callbr")
        with self.assertRaises(ValueError):
            D.project(dict(store, operands=["i32 0", store["operands"][1]]), "callbr")

    def test_syscall_bindings(self):
        rows = extract("""%a = call i64 asm "syscall", "={ax},{di},0,~{rcx},~{r11},~{memory}"(ptr %p, i64 1)
  %b = call i64 asm sideeffect "syscall", "={rax},0,{rsi},{dx},~{rcx},~{r11}"(i64 %a, ptr %p, i32 %v)""")
        a, b = rows
        bad = [dict(a, text="syscall; nop"), dict(a, signature="i32"),
               dict(a, operands=["ptr %p", "i32 %v"]),
               dict(a, constraints=a["constraints"].replace(",0,", ",r,")),
               dict(b, constraints=b["constraints"].replace("{dx}", "{si}")),
               dict(b, constraints=b["constraints"].replace(",~{r11}", ""), clobbers=["rcx"])]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows + bad), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
        self.assertEqual(report["platform_obligations"], {"syscall": 2})
        self.assertEqual(report["residual_debt"], {"MissingPrivilegeSemantics": len(bad)})
        self.assertEqual(report["MissingBinaryBinding"], len(index))
        self.assertEqual(report["instructions"][index[0]["instruction"]]["bytes"], "0f05")
        for row, slot, barrier in zip(index[:2], [1, 0], [True, False], strict=True):
            edge, = row["cfg"]
            self.assertEqual(edge["number_operand"], slot)
            self.assertEqual(edge["compiler_barrier"], barrier)
            self.assertEqual(edge["return_path"], "external")
            self.assertEqual(edge["handler"], "external")

    def test_register_instructions(self):
        rows = extract(r"""call void asm sideeffect ".byte 0xf, 0x1, 0xe8", "~{memory}"()
  %a = call { i32, i32 } asm sideeffect "xgetbv", "={ax},={dx},{cx}"(i32 1)
  %b = call { i8, i64 } asm sideeffect "rdrand $1", "={@ccc},=r"()
  %c = call { i8, i64 } asm sideeffect "rdseed $1", "={@ccc},=r"()
  %d = call i64 asm sideeffect "rdfsbase $0", "=r"()
  %e = call i64 asm sideeffect "rdgsbase $0", "=r"()
  call void asm sideeffect "wrfsbase $0", "r,~{memory}"(i64 %d)
  call void asm sideeffect "wrgsbase $0", "r,~{memory}"(i64 %e)
  %f = call i64 asm sideeffect "str $0", "=r"()
  %g = call i64 asm sideeffect "movl %es,${0:k}", "=r"()
  %h = call i64 asm sideeffect "movl %ds,${0:k}", "=r"()
  %i = call i64 asm sideeffect "movl %fs,${0:k}", "=r"()
  %j = call i64 asm sideeffect "movl %gs,${0:k}", "=r"()""")
        sync, xcr, random, _, base, _, write, _, task, segment = rows[:10]
        bad = [dict(sync, text=".byte 0xf, 0x1, 0xe9"), dict(sync, flags=[]),
               dict(xcr, constraints="={ax},={dx},{si}"), dict(xcr, operands=["ptr %p"]),
               dict(random, constraints="=r,={@ccc}"), dict(random, signature="{ i8, i32 }"),
               dict(base, text="rdfsbase $0; nop"), dict(base, signature="i32"),
               dict(write, operands=["i32 %v"]), dict(task, constraints="=m"),
               dict(task, triple="i386-unknown-linux-code16"),
               dict(segment, text="movl $0,%es"), dict(segment, constraints="=m")]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows + bad), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
        self.assertEqual(report["platform_obligations"], {"platformRegister": len(rows)})
        self.assertEqual(report["counts"]["PrivAsmTCB"], len(bad))
        self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
        self.assertEqual([report["instructions"][row["instruction"]]["bytes"]
                          for row in index[:len(rows)]],
                         ["0f01e8", "0f01d0", "480fc7f1", "480fc7f9", "f3480faec1",
                          "f3480faec9", "f3480faed1", "f3480faed9", "480f00c9",
                          "8cc1", "8cd9", "8ce1", "8ce9"])
        self.assertEqual(index[0]["cfg"][0]["order"], "hwFence")

    def test_string_moves(self):
        rows = extract("\n".join(
            f"""  %{s} = call {{ ptr, ptr }} asm sideeffect "movs{s}", "=&{{di}},=&{{si}},0,1,~{{memory}},~{{dirflag}},~{{fpsr}},~{{flags}}"(ptr %p, ptr %p)"""
            for s in "bwlq"))
        byte = rows[0]
        bad = [dict(byte, text="movsb; movsb"), dict(byte, flags=[]),
               dict(byte, constraints=byte["constraints"].replace("=&{di}", "=&r")),
               dict(byte, constraints=byte["constraints"].replace(",~{memory}", ""),
                    clobbers=["dirflag", "fpsr", "flags"]),
               dict(byte, operands=["ptr %p", "i64 0"])]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, rows + bad), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
        self.assertEqual(report["counts"]["x86lean"], len(rows))
        self.assertEqual(report["counts"]["PrivAsmTCB"], len(bad))
        self.assertEqual([report["instructions"][row["instruction"]]["bytes"]
                          for row in index[:len(rows)]], ["a4", "66a5", "a5", "48a5"])

    def test_syscall_number(self):
        a, b = extract("""%a = call i64 asm sideeffect "syscall", "={ax},{ax},{di},~{rcx},~{r11}"(i64 1, ptr %p)
  %b = call i64 asm "syscall", "={rax},{si},{rax},~{rcx},~{r11}"(i32 %v, i64 %a)""")
        good = [a, b, dict(a, operands=["i64 2", "ptr %p"])]
        bad = [dict(a, operands=[value, "ptr %p"]) for value in
               ("ptr %p", "i32 %v", "i64 undef", "i64 poison", "i64 noundef poison", "i64 ")]
        for before, after in (("={ax}", "=&{ax}"), ("={ax}", "=r"), ("{di}", "0"),
                              ("{di}", "{rax}"), ("{di}", "{r11}"), ("{di}", "{rcx}"),
                              (",{ax},", ",r,"), (",{ax},", ",{eax},")):
            bad.append(dict(a, constraints=a["constraints"].replace(before, after)))
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, good + bad), work, "llvm-mc", mapping)
                mapping.seek(0)
                index = list(map(json.loads, mapping))
            self.assertEqual(report["platform_obligations"], {"syscall": len(good)})
            self.assertEqual(report["residual_debt"], {"MissingPrivilegeSemantics": len(bad)})
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertEqual(report["MissingBinaryBinding"], len(index))
            self.assertEqual(len(report["instructions"]), 1)
            proofs = []
            for row, slot in zip(index[:3], [0, 1, 0], strict=True):
                self.assertEqual(row["category"], "x86System")
                self.assertNotIn("machine_effect", row)
                edge, = row["cfg"]
                self.assertEqual(edge["number_operand"], slot)
                for key in ("register_binding", "exception_delivery", "handler", "return_path"):
                    self.assertEqual(edge[key], "external")
                proofs.append(edge["number_certificate"])
            self.assertEqual(proofs[0], proofs[2])
            self.assertNotEqual(proofs[0], proofs[1])

            # Replay the same instruction with a wrong number slot.
            (ops, _), = D.project(b, D.lower(b))
            wrong = work / "WrongSlot.lean"
            wrong.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("0f05"), "entry") +
                             D.syscall_certificate(D.syscall_shape(b), 0, "entry", "wrong"))
            run = subprocess.run(["lake", "env", "lean", wrong], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(run.returncode, 0)
            self.assertIn("decide", run.stdout)

            # The public result pins the encoding even without the generating proof.
            check = work / "Encoding.lean"
            check.write_text(D.PRELUDE + """
open Solver.Isa.Syscall in
example (l : Layout) (n : Nat) : ¬ Numbered l n [0x90] := by
  intro h
  have impossible : Direction.enter.bytes ≠ [0x90] := by decide +kernel
  exact impossible h.1
""")
            subprocess.run(["lake", "env", "lean", check], cwd=ROOT, check=True)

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
        with self.assertRaises(ValueError):
            D.barrier_shape(dependent)
        with self.assertRaises(ValueError):
            D.barrier_shape(dict(barrier, text="\v"))

    def test_literal_backslash_precedes_hex_escape(self):
        row, = extract(r'call void asm "a\\0Ab\0A\09\\reg", ""()')
        self.assertEqual(K.asm_text(row), "a\\0Ab\n\t\\reg")
        self.assertEqual(row["text"], r"a\\0Ab\0A\09\\reg")

    def test_non_ascii_whitespace_stays_residual(self):
        # A decoded \xa0 byte is not assembler whitespace. It must not be
        # stripped away to discharge as the bare `nop` it surrounds, on
        # either the direct lowering or the projection fallback.
        for text in (r'"\A0nop"', r'"nop\A0"', r'"\A0nop\A0"', r'"\A0nop;"'):
            row, = extract(f'call void asm sideeffect {text}, ""()')
            with self.subTest(text=text):
                self.assertEqual(D.lower(row), "whitespace")
                self.assertIsNone(D.project(row, "whitespace"))
        for text in ('" nop "', r'"\09nop\09"', '"nop"'):
            row, = extract(f'call void asm sideeffect {text}, ""()')
            with self.subTest(text=text):
                case = D.lower(row)
                self.assertIsInstance(case, D.Case)
                self.assertEqual((case.asm, case.op), ("nop", ".nop none"))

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

    def test_segment_loads(self):
        site, = extract('%a = call i64 asm "mov %fs:0,$0", "=r,~{dirflag},~{fpsr},~{flags}"()')
        cases = [D.lower(site)]
        self.assertEqual(cases[0], D.lower(dict(site, text="movq %fs:0, ${0:q}")))
        for width, text in [(8, "movb %gs:-8, ${0:b}"), (16, "mov %fs:12, ${0:w}"),
                            (32, "movl %gs:2147483647, ${0:k}"), (64, "mov %fs:-2147483648, $0")]:
            cases.append(D.lower(dict(site, signature=f"i{width}", text=text)))
        entries = [(f"load{i}", case, D.encode(case, "llvm-mc")) for i, case in enumerate(cases)]
        raw = entries[0][2]
        self.assertEqual(raw.hex(), "64488b0c2500000000")
        with tempfile.TemporaryDirectory() as tmp:
            D.check_shard(entries, Path(tmp) / "Loads.lean", direct={name for name, _, _ in entries})
            # Keep the proposed operation fixed and mutate only the canonical bytes.
            bad = D.PRELUDE
            for name, offset, value in [("wrongBase", 0, 0x65), ("store", 2, 0x89),
                                        ("wrongOffset", 5, 1)]:
                changed = raw[:offset] + bytes([value]) + raw[offset + 1:]
                bad += D.certificate(cases[0], changed, name)
            result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                                    input=bad, text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            for name in ("wrongBase", "store", "wrongOffset"):
                self.assertIn(name + "Bytes", result.stdout)

        for text in ("mov %fs:2147483648,$0", "mov %gs:-2147483649,$0", "mov %fs:010,$0",
                     "mov %fs:symbol,$0", "mov %gs:0,$1", "mov %fs:0,${0:k}", "movl %gs:0,$0",
                     "mov $0,%fs:0", "lock movq %fs:0,$0", "mov %fs:0,$0; nop"):
            with self.subTest(text=text):
                self.assertIsInstance(D.lower(dict(site, text=text)), str)
        for change in (dict(signature="float"), dict(constraints="=m"), dict(operands=["i64 2"]),
                       dict(result=None), dict(clobbers=[]), dict(flags=["inteldialect"])):
            with self.subTest(change=change):
                self.assertIsInstance(D.lower(dict(site, **change)), str)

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

    def test_symbolic_rip_relative_lea(self):
        site, = extract('%a = call ptr asm "leaq ${1:c}(%rip), $0", "=r,i,~{flags}"'
                        '(ptr nonnull @MixedCase)')
        other = dict(site, flags=["sideeffect"], operands=["ptr @second"],
                     clobbers=["memory"], constraints="=r,i,~{memory}")
        invalid = [dict(site, text=text) for text in (
            "leaq ${1:C}(%rip), $0", "leaq ${0:c}(%rip), $0", "leaq ${1:c}(%rip), ${0:k}",
            "leaq ${1:c}(%rip), $0; nop", "lea symbol(%rip), $0", "lea ${1:c}(%rip), $0",
            r"leaq\0A${1:c}(%rip), $0")]
        invalid += [dict(site, operands=[arg]) for arg in
                    ("ptr %arg", "ptr @a+4", "ptr addrspace(1) @a", "i64 42")]
        invalid += [dict(site, result=None), dict(site, signature="i32"),
                    dict(site, flags=["inteldialect"]), dict(site, triple="i386-linux-gnu"),
                    dict(site, triple="x86_64-linux-gnux32"),
                    dict(site, constraints="=r,r,~{flags}"), dict(site, clobbers=[]),
                    dict(site, operands=["ptr @a", "ptr @b"])]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            with (work / "map").open("w+") as mapping:
                report = D.discharge(map(json.dumps, [site, other, *invalid]), work, "llvm-mc", mapping)
                mapping.seek(0)
                a, b, *rest = map(json.loads, mapping)
            self.assertTrue(all(row["category"] == D.TCB for row in rest))
            self.assertEqual(report["coverage"]["LocallyCertified"], 2)
            self.assertEqual(report["coverage"]["ConditionallyMachineVerified"], 0)
            self.assertEqual(a["instruction"], b["instruction"])
            record = report["instructions"][a["instruction"]]
            self.assertEqual(record["bytes"], "488d0d00000000")
            self.assertEqual(record["interface"], "symbolicLea")
            for row, symbol, barrier in [(a, "MixedCase", False), (b, "second", True)]:
                self.assertEqual(row["binary_binding"], "MissingBinaryBinding")
                self.assertNotIn("machine_effect", row)
                edge, = row["cfg"]
                self.assertEqual(edge["symbol"], symbol)
                self.assertEqual(edge["compiler_barrier"], barrier)
                self.assertEqual(edge["register_binding"], "external")
                self.assertEqual(edge["relocation"], "external")
            (ops, _), = D.project(site, D.lower(site))
            with self.assertRaises(D.Unsupported):
                D.certificate(ops[0], bytes.fromhex("488d0d01000000"), "nonzero")
            wrong = work / "WrongDestination.lean"
            wrong.write_text(D.PRELUDE + D.certificate(ops[0], bytes.fromhex("488d0500000000"), "bad"))
            result = subprocess.run(["lake", "env", "lean", wrong], cwd=ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("rfl", result.stdout)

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
        for text in ("sti; hlt; nop", "cli; nop", "rdmsr", "mov %cr3, $0"):
            with self.assertRaises(ValueError):
                D.project(dict(extract(X86)[10], text=text), "cli")

    def test_divider_clear_alternative(self):
        row, = extract('call void asm sideeffect "div $2", "{ax},{dx},r,~{flags}"(i32 0,i32 0,i32 1)')
        row = dict(row, text='; .pushsection .variant,"ax"; div $2; .popsection')
        paths = D.project(row, "alternatives")
        self.assertEqual([[c.op for c in ops] for ops, _ in paths], [[], ["⟨.div, false, .rcx⟩"]])
        self.assertEqual(paths[1][1]["fault"], "DE")
        changes = (dict(operands=["i32 1", "i32 0", "i32 1"]),
                   dict(operands=["i32 0", "i32 0", "i32 0"]),
                   dict(constraints="{ax},{cx},r,~{flags}"),
                   dict(clobbers=[], constraints="{ax},{dx},r"),
                   dict(text=row["text"].replace("div", "idiv")))
        for change in changes:
            with self.assertRaises(ValueError):
                D.project(dict(row, **change), "alternatives")
        with tempfile.TemporaryDirectory() as tmp:
            report = D.discharge([json.dumps(row) + "\n"], Path(tmp), "llvm-mc")
        self.assertEqual(report["counts"][D.TCB], 0)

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

    def test_lean_rejects_wrong_segment_bad_word_and_missing_clobber(self):
        gs = D.lower(extract(X86)[1])
        arm = D.lower(extract(ARM, "aarch64")[0])
        source = D.PRELUDE + D.certificate(gs, D.encode(gs, "llvm-mc"), "wrongSegment")
        source = source.replace("seg := some .gs", "seg := some .fs", 1)
        source += D.certificate(arm, bytes(4), "badWord")
        shape = D.barrier_shape(extract(X86)[0])
        source += D.barrier_certificate(shape, "missingClobber").replace("memory", "flags")
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Negative.lean"
            path.write_text(source)
            result = subprocess.run(["lake", "env", "lean", "-j2", path], cwd=ROOT,
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("wrongSegment", result.stdout)
            self.assertIn("badWord", result.stdout)
            self.assertIn("missingClobber", result.stdout)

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
