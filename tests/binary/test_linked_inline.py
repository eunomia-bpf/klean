"""Require kernel refusal of false operand, target and memory claims."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
import linked_sites


class LinkedInline(unittest.TestCase):
    def test_linked_transfer_and_updates(self):
        cc = ["dirflag", "fpsr", "flags"]
        tail = ",~{dirflag},~{fpsr},~{flags}"
        ptr = "ptr elementtype(i32) %p"
        call = dict(source="sample.c", function="entry", block="a", index=0,
                    triple="x86_64-unknown-linux-gnu", kind="unknown", flags=["sideeffect"],
                    callbr=False, successors=[], text="call dest", signature="i64", result="%sp1",
                    constraints="={rsp},{rsp}" + tail, operands=["i64 %sp"], clobbers=cc)
        add = dict(call, index=1, text="lock addl $1, $0", signature="void", result=None,
                   kind="x86LockRmw", constraints="=*m,ir,*m,~{memory}" + tail,
                   operands=[ptr, "i32 -3", ptr], clobbers=["memory", *cc])
        sub = dict(add, index=2, text="lock subl $1, $0", operands=[ptr, "i32 %v", ptr])
        swap = dict(call, index=3, text="xchgl $0, $1", signature="i32", result="%old",
                    constraints="=r,=*m,0,*m,~{memory},~{cc}" + tail,
                    operands=[ptr, "i32 %v", ptr], clobbers=["memory", "cc", *cc])
        stack = dict(add, index=4, text="lock addl $$0,-4(%rsp)", operands=[],
                     constraints="~{memory},~{cc}" + tail, clobbers=swap["clobbers"])
        bit = dict(add, index=5, kind="unknown", text=" btsq  $1,$0",
                   constraints="*m,Ir,~{memory}" + tail,
                   operands=["ptr elementtype(i64) %p", "i64 %bit"])
        reset = dict(bit, index=6, kind="x86LockRmw", text="lock  btrq  $1,$0")
        pause = dict(bit, index=7, text="pause", constraints="~{memory}" + tail, operands=[])
        trap = dict(pause, index=8, text=" ud2 ", constraints=tail[1:], clobbers=cc)
        sites = [call, add, sub, swap, stack, bit, reset, pause, trap]
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "extract.json").write_text(json.dumps({"function_hashes": {"entry@sample.c": "x"}}))
            (d / "sites.jsonl").write_text("".join(json.dumps(x) + "\n" for x in sites))
            with (d / "asm-index.jsonl").open("w") as index:
                for site in sites:
                    row = {k: site[k] for k in ("source", "function", "block", "index")}
                    row.update(site_sha256=str(site["index"]), category="x86lean", instruction="op")
                    if site is call:
                        row["cfg"] = [dict(callee="dest", continuation=1, instructions=["op"])]
                        self.assertFalse(linked_sites.call_family(dict(call, text="call other"), row))
                    elif site is pause or site is trap:
                        edge = dict(trap="UD") if site is trap else dict(fallthrough=True)
                        row["cfg"] = [dict(edge, instructions=["op"])]
                        other = pause if site is trap else trap
                        self.assertIsNone(linked_sites.fixed_family(other, row))
                    else:
                        row["machine_effect"] = "opMachine"
                    print(json.dumps(row), file=index)
            binary = d / "sample"
            subprocess.run(["clang", "-nostdlib", "-no-pie", "-Wl,-e,entry", "-x", "assembler",
                            "-", "-o", binary], input=""".text
.type dest,@function
dest: ret
.size dest, .-dest
.globl entry
.type entry,@function
entry:
  call dest
  lock addl $-3,8(%rdi)
  lock subl %r8d,(%rsi,%rdx,4)
  xchgl %eax,(%rax)
  lock addl $0,-4(%rsp)
  btsq %rcx,(%rdx,%rdi,8)
  lock btrq %rcx,0x150(%rax)
  pause
  ud2
  ret
.size entry, .-entry
""", text=True, check=True)
            summary, closed = linked_sites.replay(d, binary)
            self.assertEqual(closed, {json.dumps(x, sort_keys=True) for x in sites})
            self.assertEqual(summary["by_instruction"],
                             dict(call=1, lock_add=1, lock_sub=1, xchg=1, lock_add_stack=1,
                                  bts_reg=1, lock_btr_reg=1, pause=1, ud2=1))

    @unittest.skipUnless(os.getenv("VMLINUX"), "needs the matching linked image")
    def test_live_transcript(self):
        image = Path(os.environ["VMLINUX"]).read_bytes()
        _, loads, _ = linked_sites.translated.layout(image)
        transcript = {
            ("amd_pmu_cpu_prepare", "35", 3): ("0xffffffff8100ac8b", "480fab0cfa", "bts_reg"),
            ("x86_pmu_stop", "13", 4): ("0xffffffff81007b75", "490fb38650d48781", "btr_reg"),
            ("init_hybrid_pmu", "107", 1): ("0xffffffff81010555", "f04b0fab843e50010000", "lock_bts_reg"),
            ("intel_pmu_cpu_dead", "16", 2): ("0xffffffff8100ffa1", "f0480fb38850010000", "lock_btr_reg"),
            ("topa_insert_table", "27", 0): ("0xffffffff8101c616", "0f0b", "ud2"),
            ("smp_text_poke_batch_finish", "142", 0): ("0xffffffff81022190", "f390", "pause"),
        }
        seen = set()
        with (ROOT / "usecases/linux/inline-linked.jsonl").open() as stream:
            for _, fn, block, index, addr, raw, op, *_ in map(json.loads, stream):
                if (fn, block, index) in transcript:
                    self.assertEqual(transcript.pop((fn, block, index)), (addr, raw, op))
                if not raw:
                    self.assertEqual(op, "barrier")
                    continue
                pc, size = int(addr, 16), len(raw) // 2
                self.assertNotIn(pc, seen)
                seen.add(pc)
                j = linked_sites.translated.executable(loads, pc, size)
                off, va = loads[j][:2]
                self.assertEqual(image[off+pc-va:off+pc-va+size].hex(), raw)
        self.assertFalse(transcript)

    def test_false_receipts(self):
        # Use the very same definitions as the positive checks. A failed import
        # or resource exhaustion must never count as a successful rejection.
        source = (ROOT / "tests/binary/linked_inline.lean").read_text()
        claims = [
            "parseAction [0x48, 0x0f, 0xab, 8] = parseAction [0x48, 0x0f, 0xb3, 8]",
            "parseAction [0xf0, 0x48, 0x0f, 0xb3, 8] = parseAction [0x48, 0x0f, 0xb3, 8]",
            "(parseAction [0x48, 0x0f, 0xab, 0xc8]).isSome = true",
            "(parseAction [0x48, 0x0f, 0xab, 8, 0x90]).isSome = true",
            "setBit.readMem .b 0 = 9",
            "resetBit.flags.cf = false",
            "badBit.rip = 4100",
            "parseAction [0x0f, 0x0b] = some .relax",
            "(Action.fault.result 2 entry).stopped = false",
            "observe (attempt false deny permit strings) = (0, 4096, 1, 9)",
            "observe (attempt true deny permit strings) = (2, 4101, 2, 0)",
            "observe (attempt true permit deny (fillByte strings)) = (2, 4101, 0, 7)",
            "observe (attempt false deny deny entry) = (2, 4101, 0, 0)",
            "matchesLock [0x89, 3] swapSite = true",
            "lockedOp [0xf0, 0x83, 3, 2] = lockedOp [0xf0, 0x83, 3, 1]",
            "lockedOp [0xf0, 0x83, 0x2b, 1] = lockedOp [0xf0, 0x83, 3, 1]",
            "lockedOp [0xf0, 0x83, 0x44, 0x24, 0xf8, 0] = lockedOp [0xf0, 0x83, 0x44, 0x24, 0xfc, 0]",
            "decode nearCall.code.bytes = some (.user { nearCall with callee.addr := 4081 }.op)",
            "decode [0xe9, 0xeb, 0xff, 0xff, 0xff] = some (.user nearCall.op)",
            "(nearCall.result entry).readMem .q 120 = 4096",
            "(afterUpdate [0x87, 3]).readMem .d 0 = 9",
            "(afterUpdate [0xf0, 0x01, 3]).readMem .d 0 = 2",
            "(afterUpdate [0xf0, 0x29, 3]).readMem .d 0 = 16",
            "shortDecode [0x67, 0x8c, 0x27] = some (.save .gs)",
            "shortDecode [0x64, 0x67, 0x66, 0x89, 7] = some (.load .fs .d)",
            "padding 64 6 = 64",
            "decode [0xf3, 0xaa] = some (.user repeatMove)",
            "(Part.apply 2 entry (.transfer true)).getReg .d .rax = 7",
        ]
        first = source.count("\n") + 1
        source += "".join(f"example : {claim} := by decide +kernel\n" for claim in claims)
        result = subprocess.run(["lake", "env", "lean", "-j1", "-M6144", "-DwarningAsError=true",
                                 "--stdin"], input=source, cwd=ROOT, capture_output=True, text=True)
        log = result.stdout + result.stderr
        self.assertEqual(result.returncode, 1, log)
        self.assertNotRegex(log, r"(?i)out of memory|memory limit|stack overflow|heartbeat|timeout|killed")
        errors = re.findall(r"<stdin>:(\d+):\d+: error: Tactic .decide. proved that the proposition", log)
        self.assertEqual(log.count("is false"), len(claims), log)
        self.assertEqual(list(map(int, errors)), list(range(first, first + len(claims))), log)

    def test_residual_boundaries(self):
        cc = ["dirflag", "fpsr", "flags"]
        site = dict(text="movw %fs:$1,$0", kind="unknown", flags=["sideeffect"],
                    triple="i386-unknown-linux-code16", signature="i16", clobbers=cc,
                    constraints="=r,*m,~{dirflag},~{fpsr},~{flags}", callbr=False, successors=[],
                    result="%v", operands=["ptr elementtype(i16) %p"])
        self.assertEqual(linked_sites.scalar_family(site)[0], "short-load")
        for change in (dict(text="movw $0,%fs"), dict(text="movw %fs:$1,$0; cli"),
                       dict(operands=["ptr elementtype(i8) %p"]), dict(callbr=True)):
            self.assertIsNone(linked_sites.scalar_family(dict(site, **change)))
        align = dict(site, text=".p2align 4", signature="void", result=None, operands=[],
                     triple="x86_64-unknown-linux-gnu", constraints="~{dirflag},~{fpsr},~{flags}")
        self.assertEqual(linked_sites.scalar_family(align)[0], "align")
        for text in (".p2align 4,0xcc", ".p2align 4\nsti", "cli", "wrmsr", "iretq", "invlpg (%rax)"):
            self.assertIsNone(linked_sites.scalar_family(dict(align, text=text)))


if __name__ == "__main__":
    unittest.main()
