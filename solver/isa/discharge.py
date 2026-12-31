#!/usr/bin/env python3
"""Replay inline-assembly instances from kernel_extract.py --asm-jsonl.

Each distinct canonical instruction is assembled once. On x86 we check the
disassembly round trip and give Lean a post-decode Instr, trusting LLVM and
the operand translation. On AArch64 Lean decodes the actual little-endian
word. Each certificate checks a concrete execution plus an equation on all
running x86 states (GPRs, memory, RIP and stop status) or ARM progress
for any error-free state fetching that word.
Neither compiler allocation, relocations, concurrent atomicity nor a C-level
contract follows from these checks. Unsupported sites stay in PrivAsmTCB.

Run after lake build, for example
  python3 solver/isa/discharge.py sites.jsonl --json report.json
"""
import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
from itertools import zip_longest
import json
from pathlib import Path
import re
import subprocess
import tempfile

import sys
ROOT = Path(__file__).resolve().parents[2]
if str(ROOT / "extractor" / "llvm") not in sys.path:
    sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
from extract import asm_text, asm_kind

# ROOT set above
BARRIER = "emptyMemoryClobber"
TCB = "PrivAsmTCB"
BACKEND = {"x86_64": "x86lean", "aarch64": "LNSym"}
COUNTS = (BARRIER, *BACKEND.values(), TCB)


@dataclass(frozen=True)
class Case:
    arch: str
    asm: str
    op: str = ""         # X86.Op, in destination-first order
    post: str = ""       # observation on the final state t
    address: int | None = None
    law: str = ""
    reason: str = ""     # encoded but outside the ISA semantics


class Unsupported(ValueError):
    pass


def require(ok, reason="operands"):
    if not ok:
        raise Unsupported(reason)


# LLVM placeholders, including register views and GCC positional spellings.
SLOT = re.compile(r"(?:\$|%)(?:\{(\d+):([a-z])\}|(\d+))")


def slot(token, site):
    m = SLOT.fullmatch(token)
    require(m)
    i = int(m[1] or m[3])
    constraints = site["constraints"].split(",")
    require(i < len(constraints))
    c = constraints[i]
    if c.isdecimal():
        i = int(c)
        require(i < len(constraints) and constraints[i].startswith("="))
        c = constraints[i]
    return i, m[2], c.lstrip("=&")


# Concrete registers are distinct from the accumulator and address base.
REGS = ("cx", "dx", "bx", "di")
SIZES = {"b": 8, "w": 16, "l": 32, "q": 64}
SCAN = ("bsf", "bsr", "tzcnt", "lzcnt", "popcnt")
BIT = ("bt", "bts", "btr", "btc")
BIN = ("add", "sub", "or", "xor", "and")
UNARY = ("inc", "dec", "neg", "not")
LOCKABLE = (*BIN, *UNARY, "xchg", "xadd", "cmpxchg", "bts", "btr", "btc")
X86_OPS = (*LOCKABLE, *SCAN, "bt", "mov", "bswap")
MEM_VALUE = 86


@dataclass(frozen=True)
class Operand:
    text: str
    term: str
    value: int
    reg: str = ""
    address: int | None = None
    ea: str = ""


def memory(base, disp, seg, lock):
    # The concrete state has RSI = 0, RSP = 512, FS = 8192 and GS = 4096.
    addr = {"": 0, "gs": 4096, "fs": 8192}[seg] + disp + (512 if base == "rsp" else 0)
    fields = []
    if base:
        fields.append(f"base := some .{base}")
    if disp:
        fields.append(f"disp := {disp % (1 << 64)}")
    if seg:
        fields.append(f"seg := some .{seg}")
    if lock:
        fields.append("lock := true")
    text = (f"%{seg}:" if seg else "") + (str(disp) if disp or not base else "")
    if base:
        text += f"(%{base})"
    ea = "{" + ", ".join(fields) + "}"
    return Operand(text, f"(.mem {ea})", MEM_VALUE, address=addr, ea=ea)


def register(name, suffix, value):
    printed = {"q": "r" + name, "l": "e" + name, "w": name,
               "b": name.rstrip("x") + "l"}[suffix]
    return Operand("%" + printed, f"(.reg .r{name})", value, "r" + name)


def x86_operand(token, site, suffix, lock):
    seg = ""
    if token.startswith(("%gs:", "%fs:")):
        seg, token = token[1:3], token[4:]
    if m := re.fullmatch(r"(-?\d+)?\(%(rsp|rsi)\)", token):
        disp = int(m[1] or 0)
        require(-512 <= disp < 2**31 and (m[2] == "rsp" or disp >= 0))
        return memory(m[2], disp, seg, lock)
    if re.fullmatch(r"\$\$-?\d+", token):
        require(not seg)
        v = int(token[2:])
    else:
        i, view, c = slot(token, site)
        if c == "*m" and not view:
            return memory("rsi", 0, seg, lock)
        if view == "a" and c == "i":
            # Absolute symbolic address, with a concrete relocation value.
            return memory("", 256, seg, lock)
        require(not seg)
        if re.fullmatch("[riqeI]+", c) and ("r" in c or "q" in c):
            require(i < len(REGS) and view in (None, "k" if suffix == "l" else suffix))
            return register(REGS[i], suffix, i + 3)
        require(c in ("i", "I") and view is None)
        args = iter(site["operands"])
        arg = ""
        for j, constraint in enumerate(site["constraints"].split(",")):
            if constraint.startswith(("!", "~")) or (constraint.startswith("=") and "*" not in constraint):
                continue
            arg = next(args, "")
            if j == i:
                break
        require(re.fullmatch(r"i\d+ -?\d+", arg))
        v = int(arg.split()[-1])
        require(c != "I" or 0 <= v <= 31)
    require(0 <= v < 1 << min(31, SIZES[suffix]))
    return Operand(f"${v}", f"(.imm {v})", v)


def rip_lea(site, args):
    """One 64-bit register result, no relocations or address inputs."""
    match = re.fullmatch(r"(-?(?:0|[1-9][0-9]{0,9}))?\(%rip\)\s*,\s*\$(?:0|\{0:q\})", args)
    require(match and site["signature"] == "i64" and not site["operands"])
    require(re.fullmatch(r"=&?r(?:,~\{[^,{}]+\})*", site["constraints"]))
    disp = int(match[1] or 0)
    require(-(1 << 31) <= disp < (1 << 31))
    value = disp % (1 << 64)
    dst = register(REGS[0], "q", 0)
    asm = f"leaq {disp or ''}(%rip), {dst.text}"
    op = f".lea .q .{dst.reg} {{ ripRel := true, disp := {value} }}"
    law = (f"dataOf (X86.step INSTR u) = dataOf ((u.setReg .q .{dst.reg} "
           f"(nr + {value})).setRip nr) := by\n"
           f"    intro u nr\n    exact congrArg dataOf (Klean.Isa.IsaDischarge.ripLea .{dst.reg} "
           f"{value} INSTR.len u rfl).1")
    return Case("x86_64", asm, op, f"t.getReg .q .{dst.reg} = t.rip + {value}", law=law)


def effect(op, size, dst, src):
    """Equation on all running CPUs, including both data-dependent outcomes."""
    indexed_bit = op in BIT and dst.address is not None and bool(src.reg)
    if op == "bt" and not indexed_bit:
        return "dataOf (X86.step INSTR u) = dataOf (u.setRip nr) := rfl"
    bindings = [f"let z : Size := {size}"]
    if not indexed_bit:
        bindings.append(f"let d : Operand := {dst.term}")
    if op not in UNARY and op != "bt":
        bindings.append(f"let b := u.readOperand z nr {src.term}")
    write = "u.writeOperand z nr d"
    guard = None
    if op in BIT:
        if indexed_bit:
            # The addressed byte depends on the signed bit offset.
            bindings.append(f"let ba := bitStringByte u z {dst.ea} .{src.reg} false nr")
            if op != "bt":
                bindings += ["let a := u.readMem .b ba", "let k := (1 : Val) <<< (b.toNat % 8)"]
            write = "u.writeMem .b ba"
            guard = ("!canonical ba", "(u.regs, u.mem, u.rip, true)")
        elif op != "bt":
            bindings += ["let a := u.readOperand z nr d", "let k := (1 : Val) <<< (b.toNat % z.bits)"]
        value = {"bts": "a ||| k", "btr": "a &&& ~~~k", "btc": "a ^^^ k"}.get(op)
        after = f"{write} (Value.trunc {'.b' if guard else 'z'} ({value}))" if value else "u"
    elif op in SCAN:
        fn = {"bsr": "bitScanReverse", "bsf": "bitScanForward", "tzcnt": "ctz",
              "lzcnt": "clz", "popcnt": "popCount"}[op]
        after = f"{write} (BitVec.ofNat 64 (Value.{fn} z b))"
        if op in ("bsf", "bsr"):
            guard = ("Value.isZero z b", "dataOf (u.setRip nr)")
    elif op == "bswap":
        after = f"{write} (Value.bswap z b)"
    elif op == "mov":
        after = f"{write} b"
    else:
        bindings.append("let a := u.readOperand z nr d")
        if op == "cmpxchg":
            guard = ("Value.trunc z (u.getReg z .rax) == Value.trunc z a",
                     f"dataOf (({write} b).setRip nr)")
            after = "u.setReg z .rax a"
        elif op == "xchg":
            after = f"({write} b).setReg z .{src.reg} a"
        elif op == "xadd":
            after = f"(u.setReg z .{src.reg} a).writeOperand z nr d (Value.trunc z (a + b))"
        else:
            result = {"add": "a + b", "sub": "a - b", "inc": "a + 1", "dec": "a - 1",
                      "neg": "0 - a", "not": "~~~a", "and": "a &&& b",
                      "or": "a ||| b", "xor": "a ^^^ b"}[op]
            after = f"{write} (Value.trunc z ({result}))"
    rhs = f"dataOf (({after}).setRip nr)"
    proof = "rfl"
    if guard:
        condition, yes = guard
        rhs = f"if {condition} then {yes} else {rhs}"
        names = " ".join(line.split()[1] for line in bindings)
        proof = f"by\n  intro u nr {names}\n  exact dataOf_ite ({condition}) _ _"
    return "\n    ".join(bindings + [f"dataOf (X86.step INSTR u) = {rhs} := {proof}"])


def x86(site, text):
    lock = re.match(r"lock(?:\s*;\s*|\s+)", text)
    if lock:
        text = text[lock.end():]
    parts = text.split(None, 1)
    require(len(parts) == 2, "unsupported")
    mnemonic, args = parts
    if not lock and mnemonic in ("lea", "leaq"):
        return rip_lea(site, args)
    if mnemonic in X86_OPS:
        width = {"i8": "b", "i16": "w", "i32": "l", "i64": "q", "ptr": "q"}
        suffix = width.get(site["signature"])
        require(suffix and mnemonic in (*SCAN, "bswap"), "implicit-width")
    else:
        mnemonic, suffix = mnemonic[:-1], mnemonic[-1]
        require(mnemonic in X86_OPS and suffix in SIZES, "unsupported")
    n = SIZES[suffix]
    size = "." + ("d" if suffix == "l" else suffix)
    mask = (1 << n) - 1
    tokens = [arg.strip() for arg in args.split(",")]
    require(len(tokens) == (1 if mnemonic in (*UNARY, "bswap") else 2))
    # Explicit register operands need no allocation. Keep them separate
    # from numbered slots so an allocation cannot alias a literal register.
    fixed = {}
    if not any(SLOT.search(token) for token in tokens):
        for name, value in [("ax", MEM_VALUE), *zip(REGS, range(3, 3 + len(REGS)))]:
            reg = register(name, suffix, value)
            fixed[reg.text] = reg
    dst = fixed.get(tokens[-1]) or x86_operand(tokens[-1], site, suffix, bool(lock))
    require(dst.reg or dst.address is not None)
    require(not lock or (mnemonic in LOCKABLE and dst.address is not None), "invalid-lock")
    src = dst
    if len(tokens) == 2:
        src = fixed.get(tokens[0]) or x86_operand(tokens[0], site, suffix, False)
    require(len(tokens) == 1 or src.address is None or dst.address is None)
    asm = ("lock " if lock else "") + mnemonic + suffix + " "
    asm += (src.text + ", " if len(tokens) == 2 else "") + dst.text
    pair = f"{size} {dst.term} {src.term}"
    a, b = dst.value, src.value
    extra = ""
    if mnemonic in UNARY:
        op = f".un .{mnemonic} {size} {dst.term}"
        result = {"inc": a + 1, "dec": a - 1, "neg": -a, "not": ~a}[mnemonic]
    elif mnemonic in BIN:
        op = f".bin .{mnemonic} {pair}"
        result = {"add": a + b, "sub": a - b, "or": a | b, "and": a & b, "xor": a ^ b}[mnemonic]
    elif mnemonic in BIT:
        require(n > 8 and src.address is None and b < n)
        op = f".bit .{mnemonic} {pair}"
        bit = 1 << b
        result = {"bt": a, "bts": a | bit, "btr": a & ~bit, "btc": a ^ bit}[mnemonic]
        extra = " ∧ t.flags.cf = " + str(bool(a & bit)).lower()
    elif mnemonic in SCAN:
        require(dst.reg and n > 8 and (src.reg or src.address is not None))
        op = f".bitcnt .{mnemonic} {size} .{dst.reg} {src.term}"
        result = {"bsr": b.bit_length() - 1, "lzcnt": n - b.bit_length(),
                  "popcnt": b.bit_count()}.get(mnemonic, (b & -b).bit_length() - 1)
    elif mnemonic == "bswap":
        require(dst.reg and n in (32, 64))
        op = f".bswap {size} .{dst.reg}"
        result = int.from_bytes(a.to_bytes(n // 8, "little"), "big")
    elif mnemonic == "mov":
        op, result = f".mov {pair}", b
    else:
        require(src.reg and dst.address is not None)
        op = f".{mnemonic} {size} {dst.term} .{src.reg}"
        result = b
        if mnemonic == "xchg":
            op = f".xchg {pair}"
        if mnemonic in ("xadd", "xchg"):
            extra = f" ∧ t.getReg {size} .{src.reg} = {a}"
            if mnemonic == "xadd":
                result += a
        else:
            extra = " ∧ t.flags.zf = true"
    read = f"t.getReg {size} .{dst.reg}" if dst.reg else f"t.readMem {size} {dst.address}"
    post = f"{read} = {result & mask}{extra}"
    mem = dst.address if dst.address is not None else src.address
    return Case("x86_64", asm, op, post, mem, effect(mnemonic, size, dst, src))


def arm_reg(token, site):
    if m := re.fullmatch(r"([xw])([0-9]|[12][0-9]|30)", token):
        return m[1], int(m[2])
    i, view, c = slot(token, site)
    require(c == "r" and i < 31 and view in (None, "x", "w"))
    return view or "x", i


def arm(site, text):
    if text == "nop":
        return Case("aarch64", text)
    if re.fullmatch(r"(?:dmb|dsb) (?:sy|st|ld|(?:ish|osh|nsh)(?:ld|st)?)|isb(?: sy)?"
                    r"|msr daif(?:set|clr),\s*#2", text):
        return Case("aarch64", text, reason=text.split()[0])
    if asm_kind(site) == "armLse":
        text = re.sub(r"^\.arch_extension\s+lse\s+", "", text)
        op, args = text.split(None, 1)
        *regs, mem = (arg.strip() for arg in args.split(","))
        require(len(regs) == (1 if op.startswith("st") else 2))
        if re.fullmatch(r"\[x(?:[0-9]|[12][0-9]|30)\]", mem):
            addr = mem
        else:
            i, view, c = slot(mem, site)
            require(c in ("*Q", "*m") and not view)
            addr = "[x30]"
        operands = [f"{w}{i}" for w, i in (arm_reg(r, site) for r in regs)]
        require("x30" not in operands and "w30" not in operands)
        return Case("aarch64", op + " " + ", ".join([*operands, addr]), reason="lse")
    parts = text.split(None, 1)
    require(len(parts) == 2 and parts[0] in ("add", "sub", "eor", "orr", "and", "rev"), "unsupported")
    op, args = parts
    regs = [arm_reg(arg.strip(), site) for arg in args.split(",")]
    require(len(regs) == (2 if op == "rev" else 3) and len({w for w, _ in regs}) == 1)
    width, dst = regs[0]
    bits = 64 if width == "x" else 32
    # The proof initializes Xn to n+3 for each referenced source.
    x = regs[1][1] + 3
    if op == "rev":
        result = int.from_bytes(x.to_bytes(bits // 8, "little"), "big")
    else:
        y = regs[2][1] + 3
        result = {"add": x + y, "sub": x - y, "eor": x ^ y, "orr": x | y, "and": x & y}[op]
    asm = op + " " + ", ".join(f"{w}{i}" for w, i in regs)
    return Case("aarch64", asm, post=f"read_gpr 64 {dst} t = {result % (1 << bits)}")


def lower(site):
    """Return a canonical instruction or a reason for leaving the site open."""
    if site["callbr"] or site.get("successors"):
        return "callbr"
    # Match the compiler-barrier boundary. Empty statements with inputs
    # still carry an operand dependency that the identity proof omits.
    if asm_kind(site) == BARRIER:
        clobbers = ",".join("~{" + c + "}" for c in site["clobbers"])
        if (site["signature"] == "void" and site.get("result") is None and not site["operands"]
                and site["constraints"] == clobbers and site.get("kind") == BARRIER):
            return BARRIER
        return "empty-with-operands"
    if "inteldialect" in site["flags"]:
        return "dialect"
    arch = site["triple"].partition("-")[0]
    text = asm_text(site).strip().rstrip(";").strip()
    # Case matters for operand modifiers. Do not fold a distinct modifier
    # into the supported grammar while normalizing mnemonics.
    if re.search(r"\$\{\d+:[A-Z]\}", text):
        return "modifier"
    text = text.lower()
    if not text:
        return "empty-other"
    if ".altinstructions" in text:
        return "alternatives"
    try:
        if arch == "aarch64":
            return arm(site, text)
        if arch != "x86_64":
            return "target"
        if system := re.search(r"\b(?:rdmsr|wrmsr|cli|sti|[msl]fence)\b|%cr\d+", text):
            return "control-register" if system[0].startswith("%cr") else system[0]
        if re.match(r"callq?\s", text):
            return "call"
        if text == "nop":
            return Case(arch, text, ".nop none")
        if re.match(r"lock\s+cmpxchg16b\s", text):
            return "cmpxchg16b"
        return x86(site, text)
    except Unsupported as exc:
        return str(exc)


def encode(case, mc):
    """Require a single concrete instruction. No symbolic fixups or extra rows."""
    cmd = [mc, "-triple=" + case.arch]
    if case.reason == "lse":
        cmd.append("-mattr=+lse")
    out = subprocess.run([*cmd, "--show-encoding"], text=True, input=case.asm + "\n",
                         check=True, capture_output=True).stdout
    encodings = re.findall(r"encoding:\s*\[([^\]]*)\]", out)
    if len(encodings) != 1 or not re.fullmatch(r"0x[0-9a-fA-F]{2}(?:,\s*0x[0-9a-fA-F]{2})*", encodings[0]):
        raise ValueError(f"incomplete encoding for {case.asm}: {out}")
    data = bytes(int(b, 16) for b in encodings[0].split(","))
    if case.arch == "aarch64":
        if len(data) != 4:
            raise ValueError(f"bad AArch64 word for {case.asm}")
    else:
        dis = subprocess.run([*cmd, "--disassemble"], input=encodings[0].replace(",", " ") + "\n",
                             text=True, capture_output=True, check=True)
        decoded = " ".join(dis.stdout.replace(".text", "").split())
        if dis.stderr or decoded != case.asm or not 1 <= len(data) <= 15:
            raise ValueError(f"round trip failed for {case.asm}: {decoded}")
    return data


PRELUDE = """import Solver.Isa.AsmDischarge
import Klean.Isa.X86
import Klean.Isa.Arm
import Klean.AxiomGate

open X86
def dataOf (s : Cpu) := (s.regs, s.mem, s.rip, s.stopped)
theorem dataOf_ite (p : Prop) [Decidable p] (x y : Cpu) :
    dataOf (if p then x else y) = if p then dataOf x else dataOf y := by split <;> rfl

def initial (address : BitVec 64) : Cpu :=
  let s : Cpu := { gsBase := 4096, fsBase := 8192 }
  let s := (s.setReg .q .rax 86).setReg .q .rsp 512
  let s := (s.setReg .q .rcx 3).setReg .q .rdx 4
  let s := (s.setReg .q .rbx 5).setReg .q .rdi 6
  s.writeMem .q address 86
"""


def certificate(case, data, name):
    if case.arch == "x86_64":
        encoded = ", ".join(f"0x{b:02x}" for b in data)
        length = f"({name}Bytes.length)"
        law = case.law or "dataOf (X86.step INSTR u) = dataOf (u.setRip nr) := rfl"
        return f"""
def {name}Bytes : List (BitVec 8) := [{encoded}]
def {name}Instr : Instr := ⟨{case.op}, {length}⟩
theorem {name}Effect (s : Cpu) :
    let u := {{s with ms := none}}
    let nr := u.rip + {len(data)}
    {law.replace("INSTR", name + "Instr")}
theorem {name} : let t := X86.step {name}Instr (initial {case.address or 0})
    t.stopped = false ∧ t.rip = {len(data)}{(' ∧ ' + case.post) if case.post else ''} :=
  by decide +kernel
"""
    word = int.from_bytes(data, "little")
    start = f"{{ ArmState.default with program := [(0, {name}Raw)] }}"
    for i in sorted(set(re.findall(r"[xw](\d+)", case.asm)[1:])):
        start = f"write_gpr 64 {i} {int(i)+3} ({start})"
    return f"""
def {name}Raw := 0x{word:08x}#32
theorem {name}Effect (s : ArmState) (ok : read_err s = .None)
    (fetched : fetch_inst (read_pc s) s = some {name}Raw) :
    read_pc (stepi s) = read_pc s + 4 ∧ read_err (stepi s) = .None := by
  have dec : (decode_raw_inst {name}Raw).isSome = true := by decide +kernel
  rw [Klean.Isa.Arm.stepi_decode ok fetched (Option.some_get dec).symm]
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all exact ok⟩
theorem {name} : let t := stepi ({start})
    (decode_raw_inst {name}Raw).isSome = true ∧ read_err t = StateError.None ∧
    read_pc t = 4{(' ∧ ' + case.post) if case.post else ''} :=
  by decide +kernel
"""


def check_shard(entries, path):
    names = [name for name, _, _ in entries]
    names += [name + "Effect" for name, _, _ in entries]
    source = PRELUDE + "".join(certificate(case, data, name) for name, case, data in entries)
    source += """
open Lean in
run_cmd do
  let env ← getEnv
  for n in [""" + ", ".join("``" + name for name in names) + """] do
    unless Klean.constantOk env n do throwError "unexpected axioms in {n}"
"""
    path.write_text(source)
    subprocess.run(["lake", "env", "lean", "-j2", str(path.resolve())], cwd=ROOT, check=True)


def discharge(sites, work, mc, mapping=None):
    counts, prefix = Counter(), Counter()
    reasons, cases, uses = Counter(), {}, Counter()
    targets, x86_groups = Counter(), Counter()
    functions, residual = set(), set()
    digest = hashlib.sha256()
    last = None
    for line in sites:
        digest.update(line.encode())
        row = json.loads(line)
        # Accept both the flat extractor stream and the nested Asm.Key layout.
        fn = row["source"], row["function"]
        functions.add(fn)
        site = row.get("site", row)
        if fn != last:
            after_branch = False
            last = fn
        targets[site["triple"]] += 1
        case = lower(site)
        name = None
        if isinstance(case, Case):
            name = cases.setdefault(case, f"insn{len(cases)}")
            uses[name] += 1
            if case.arch == "x86_64":
                if case.asm.startswith("lock "):
                    x86_groups["lock"] += 1
                elif "%gs:" in case.asm:
                    x86_groups["gs"] += 1
                else:
                    x86_groups["other"] += 1
            reason = case.reason
            category = TCB if reason else BACKEND[case.arch]
        else:
            category = BARRIER if case == BARRIER else TCB
            reason = case
        if category == TCB:
            residual.add(fn)
            reasons[reason] += 1
        counts[category] += 1
        # Older extractors swallowed the rest of a function at a multiline
        # callbr. Show the corresponding prefix without dropping any records.
        if not after_branch:
            prefix[category] += 1
        after_branch |= site["callbr"]
        if mapping:
            row = dict(source=fn[0], function=fn[1], block=site["block"], index=site["index"])
            # Normalize to the flat layout before hashing the complete key.
            fields = dict(site, source=fn[0], function=fn[1])
            key = json.dumps(fields, sort_keys=True, separators=(",", ":")).encode()
            row.update(site_sha256=hashlib.sha256(key).hexdigest(), category=category, instruction=name)
            if category == TCB:
                row["reason"] = reason
            print(json.dumps(row), file=mapping)
    evidence, checks = {}, []
    for case, name in cases.items():
        data = encode(case, mc)
        record = {"sites": uses[name], "asm": case.asm, "arch": case.arch, "bytes": data.hex()}
        if case.arch == "aarch64":
            record["word"] = f"0x{int.from_bytes(data, 'little'):08x}"
        else:
            record["instr"] = f"X86.Instr.mk ({case.op}) {len(data)}"
        if case.reason:
            record["reason"] = case.reason
        else:
            record["effect"] = name + "Effect"
            record["theorem"] = name
            checks.append((name, case, data))
        evidence[name] = record
    for i in range(0, len(checks), 32):
        check_shard(checks[i:i+32], work / f"Asm{i//32}.lean")

    def totals(c):
        return {"sites": sum(c.values()), **{k: c[k] for k in COUNTS}}

    return {"scope": "canonical operands, sequential ISA effects and concrete execution",
            "input_sha256": digest.hexdigest(),
            "counts": totals(counts), "through_first_callbr": totals(prefix),
            "functions": {"with_sites": len(functions), "with_residual": len(residual),
                          "all_sites_discharged": len(functions) - len(residual)},
            "targets": dict(targets), "x86_groups": dict(x86_groups),
            "tcb_reasons": dict(reasons), "certificates": len(checks), "instructions": evidence}


def compare_mapping(previous, current):
    """Check residual inclusion on identical ordered extractor sites.

    Certificate numbers depend on encounter order and may change. Compare the
    complete site digest instead, including operands, constraints and location.
    """
    retained = removed = 0
    for n, (old, new) in enumerate(zip_longest(previous, current), 1):
        if old is None or new is None:
            raise ValueError(f"assembly mapping length changed at row {n}")
        before, after = json.loads(old), json.loads(new)
        if before["site_sha256"] != after["site_sha256"]:
            raise ValueError(f"assembly site changed at row {n}")
        a, b = before["category"], after["category"]
        if a not in COUNTS or b not in COUNTS:
            raise ValueError(f"unknown assembly category at row {n}")
        if a != TCB and a != b:
            raise ValueError(f"assembly regression at row {n}: {a} -> {b}")
        retained += b == TCB
        removed += a == TCB and b != TCB
    return {"previous": retained + removed, "current": retained, "removed": removed}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sites", type=Path)
    ap.add_argument("--json", type=Path, required=True)
    ap.add_argument("--mapping", type=Path, help="optional JSONL index by site")
    ap.add_argument("--previous-mapping", type=Path,
                    help="require the same ordered sites and preserve every prior discharge")
    ap.add_argument("--llvm-mc", default="llvm-mc")
    ap.add_argument("--lean-dir", type=Path, help="retain the generated certificate shards")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp, args.sites.open() as sites:
        work = args.lean_dir or Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryFile(mode="w+") as mapping:
            need_index = args.mapping or args.previous_mapping
            report = discharge(sites, work, args.llvm_mc, mapping if need_index else None)
            if args.previous_mapping:
                mapping.seek(0)
                with args.previous_mapping.open() as previous:
                    report["residual_comparison"] = compare_mapping(previous, mapping)
            if args.mapping:
                mapping.seek(0)
                with args.mapping.open("w") as out:
                    out.writelines(mapping)
        args.json.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report["counts"]))


if __name__ == "__main__":
    main()
