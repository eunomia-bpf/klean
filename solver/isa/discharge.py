#!/usr/bin/env python3
"""Replay inline-assembly instances from klean-extract llvm --asm-jsonl.

Each distinct canonical instruction is assembled once. On x86 we check the
disassembly round trip with Capstone and give Lean a post-decode Instr,
trusting LLVM, Capstone and the operand translation. Displacement-only
segment loads and register pair arithmetic also check the complete encoding.
The latter proves both
retirement and divide errors. System transfers use a separate ring-zero
interface with explicit platform obligations. On
AArch64 Lean decodes the little-endian word. Certificates check effects on
running x86 states or ARM progress for any error-free state fetching the
word. Platform transfers can require
additional readiness, response and fault premises.
Direct instructions and zero-instruction barriers also replay against
machine traces under an explicit site and binary binding premise. A path
through a larger template cannot inherit a constituent's machine proof.
Neither compiler allocation, relocations nor a C-level contract follows from
these checks. One-cell LOCK instructions also get atomicity receipts, which
assume the x86-TSO word model. Unsupported sites stay in PrivAsmTCB.

Run after lake build, for example
  python3 solver/isa/discharge.py sites.jsonl --json report.json
"""
import argparse
from collections import Counter
from dataclasses import dataclass, replace
import hashlib
from itertools import zip_longest
import json
from pathlib import Path
import subprocess
import tempfile

import sys
ROOT = Path(__file__).resolve().parents[2]
if str(ROOT / "extractor" / "llvm") not in sys.path:
    sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
from extract import asm_text, asm_kind
import templates
from templates import binary, decimal, split_op, placeholder, position
import capstone_decode as decoder

# ROOT set above
BARRIER = "emptyMemoryClobber"
TCB = "PrivAsmTCB"
BACKEND = {"x86_64": "x86lean", "aarch64": "LNSym"}
COUNTS = (BARRIER, "emptyRegister", *BACKEND.values(), "x86System", TCB)


@dataclass(frozen=True)
class Case:
    arch: str
    asm: str
    op: str = ""         # X86.Op, in destination-first order
    post: str = ""       # observation on the final state t
    address: int | None = None
    law: str = ""
    reason: str = ""     # encoded but outside the ISA semantics
    kind: str = ""
    lengths: tuple[int, ...] = ()
    exact_decode: bool = False
    test_byte: tuple[int, str] | None = None  # mask and flag output (same bytes for Z and NZ)
    cmpxchg_size: str | None = None


class Unsupported(ValueError):
    pass


def require(ok, reason="operands"):
    if not ok:
        raise Unsupported(reason)


def signed(text):
    return decimal(text.removeprefix("-"))


def displacement(text):
    digits = text.removeprefix("-")
    return decimal(digits) and len(digits) <= 10 and (digits == "0" or digits[0] != "0")


def integer_literal(text):
    if text.startswith(("0x", "0X")):
        return len(text) > 2 and all(c in "0123456789abcdefABCDEF" for c in text[2:])
    return decimal(text) and (text == "0" or text[0] != "0")


def identifier(text, prefixes="%"):
    return (len(text) > 1 and text[0] in prefixes and text.isascii()
            and all(c.isalnum() or c in "-$._" for c in text[1:]))


def typed(arg, *types):
    ty, _, value = arg.partition(" ")
    return ty in types and bool(value) and "\n" not in value


def scalar(arg, ty, bits=None, max_digits=None):
    actual, _, value = arg.partition(" ")
    if ty != actual:
        return False
    if identifier(value):
        return True
    if not signed(value) or (max_digits and len(value.removeprefix("-")) > max_digits):
        return False
    return bits is None or -(1 << (bits - 1)) <= int(value) < 1 << bits


def pointer(arg, element=None, prefixes="%", *, opaque=False):
    if not arg.startswith("ptr "):
        return False
    field = arg[4:].removeprefix("nonnull ")
    ty, sep, name = field.partition(") ")
    if not sep or not ty.startswith("elementtype(") or not ty[12:] or ")" in ty:
        return False
    if element is not None and ty[12:] != element:
        return False
    if opaque:
        return len(name) > 1 and name[0] in prefixes and not any(c.isspace() for c in name)
    return identifier(name, prefixes)


def uncomment(text):
    return "\n".join(line.partition("#")[0] for line in text.split("\n"))


def words(text):
    """Yield whole words and explicit control/debug register references in order."""
    start = 0
    for i, c in enumerate(text + " "):
        if not (c.isalnum() or c == "_"):
            if start < i:
                token = text[start:i]
                if (start and text[start-1] == "%" and token[:2] in ("cr", "dr", "db")
                        and token[2:3].isdecimal()):
                    yield "%" + token[:2]
                yield token
            start = i + 1


def instruction_pair(text):
    """Require a statement separator without consuming extra instructions."""
    if ";" in text:
        first, _, second = text.partition(";")
    else:
        first, _, second = text.partition("\n")
    return first.rstrip(), second.lstrip()


def unlock(text):
    rest = text[4:]
    if text.startswith("lock") and (rest.startswith(";") or rest[:1].isspace()):
        return True, rest.lstrip().removeprefix(";").lstrip()
    return False, text


def register_transfer(text, prefixes, digits):
    op, left, right = binary(text)
    if op in ("mov", "movq") and "$0" in (left, right):
        reg = right if left == "$0" else left
        if len(reg) == 4 and reg[:3] in prefixes and reg[3] in digits:
            return right == "$0", reg[3]


def arm_number(token):
    return token[:1] in ("x", "w") and decimal(token[1:]) and len(token) <= 3 and (
        token[1:] == "0" or token[1] != "0" and int(token[1:]) <= 30)


def slot(token, site):
    parsed = placeholder(token)
    require(parsed and (parsed[1] is None or parsed[1].islower()))
    i, view = parsed
    constraints = site["constraints"].split(",")
    require(i < len(constraints))
    c = constraints[i]
    if c.isdecimal():
        i = int(c)
        require(i < len(constraints) and constraints[i].startswith("="))
        c = constraints[i]
    return i, view, c.lstrip("=&")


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
    if token.endswith(("(%rsp)", "(%rsi)")) and (not token[:-6] or signed(token[:-6])):
        base, disp = token[-4:-1], int(token[:-6] or 0)
        require(-512 <= disp < 2**31 and (base == "rsp" or disp >= 0))
        return memory(base, disp, seg, lock)
    if token.startswith("$$") and signed(token[2:]):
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
        if set(c) <= set("riqeI") and ("r" in c or "q" in c):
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
        ty, _, val = arg.partition(" ")
        require(ty.startswith("i") and decimal(ty[1:]) and signed(val))
        v = int(val)
        require(c != "I" or 0 <= v <= 31)
    require(0 <= v < 1 << min(31, SIZES[suffix]))
    return Operand(f"${v}", f"(.imm {v})", v)


@dataclass(frozen=True)
class SegmentFamily:
    op: str
    suffix: str
    segment: str
    symbol: str


def segment_family(site):
    """Keep symbolic inputs and allocation constraints until linked replay."""
    mnemonic, _, rest = site["text"].partition(" ")
    op, suffix = mnemonic[:-1], mnemonic[-1:]
    if (op not in ("mov", "inc", "dec") or suffix not in SIZES or not rest.startswith(("%fs:", "%gs:"))
            or not site["triple"].startswith("x86_64-") or site["callbr"]
            or site["successors"] or site["flags"] not in ([], ["sideeffect"]) or not site["operands"]):
        return None
    segment, args = rest[1:3], rest[4:]
    symbol = site["operands"][0].rpartition("@")[2]
    if not templates.symbol(symbol, "$"):
        return None
    ty = f"i{SIZES[suffix]}"
    ptr = f"ptr nonnull elementtype({ty}) @{symbol}"
    cc = ["dirflag", "fpsr", "flags"]
    if op == "mov":
        output = "=q" if suffix == "b" else "=r"
        if args == "${1:a}, $0":
            inputs = output + ",i"
            valid = site["operands"] == [f"ptr nonnull @{symbol}"]
        elif args == "$1, $0":
            inputs = output + ",*m"
            valid = site["operands"] == [ptr] or (
                suffix == "q" and site["operands"] == [f"ptr nonnull elementtype(ptr) @{symbol}"])
        else:
            return None
        valid = valid and site["signature"] == ty and site["result"]
    else:
        if suffix == "b" or args != "$0" or site["operands"] != [ptr, ptr]:
            return None
        if site["signature"] == "void":
            inputs, valid = "=*m,*m", site["result"] is None
        else:
            inputs = "=*m,={@cce},*m"
            cc.insert(0, "memory")
            valid = site["signature"] == "i8" and site["result"] and site["flags"] == ["sideeffect"]
    if (valid and site["clobbers"] == cc
            and site["constraints"] == inputs + "".join(",~{" + c + "}" for c in cc)):
        return SegmentFamily(op, suffix, segment, symbol)
    return None


def segment_read(site, mnemonic, match):
    """Infer a displacement-only MOV width from its sole register output."""
    seg, literal, view = match
    suffix = {"i8": "b", "i16": "w", "i32": "l", "i64": "q"}.get(site["signature"])
    require(suffix and mnemonic in ("mov", "mov" + suffix))
    require(view in (None, "k" if suffix == "l" else suffix))
    require(site.get("result") and not site["operands"])
    require(set(site["flags"]) <= {"sideeffect", "alignstack"})
    require(set(site["clobbers"]) <= {"dirflag", "fpsr", "flags", "memory"})
    output, *rest = site["constraints"].split(",")
    require(output in ("=r", "=&r") and rest == ["~{" + c + "}" for c in site["clobbers"]])
    disp = int(literal)
    require(-(1 << 31) <= disp < (1 << 31))
    src = memory("", disp, seg, False)
    dst = register(REGS[0], suffix, 3)
    size = "." + ("d" if suffix == "l" else suffix)
    value = disp % (1 << 64)
    law = (f"dataOf (X86.step INSTR u) = dataOf ((u.setReg {size} .{dst.reg} "
           f"(u.readMem {size} (u.{seg}Base + {value}))).setRip nr) := by\n"
           f"    intro u nr\n    exact congrArg dataOf (Klean.Isa.IsaDischarge.segmentRead "
           f".{seg} {size} {value} .{dst.reg} INSTR.len u rfl).1")
    return Case("x86_64", f"mov{suffix} {src.text}, {dst.text}",
                f".mov {size} {dst.term} {src.term}", f"t.getReg {size} .{dst.reg} = {src.value}",
                src.address % (1 << 64), law, exact_decode=True)


def rip_lea(site, args):
    """One 64-bit register result, no relocations or address inputs."""
    _, src, dst = binary("lea " + args, space_before=True)
    require(src.endswith("(%rip)") and (not src[:-6] or displacement(src[:-6]))
            and dst in ("$0", "${0:q}") and site["signature"] == "i64" and not site["operands"])
    output, *clobbers = site["constraints"].split(",")
    require(output in ("=r", "=&r") and all(c.startswith("~{") and c.endswith("}") and c[2:-1]
            and not set("{}").intersection(c[2:-1]) for c in clobbers))
    disp = int(src[:-6] or 0)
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


def symbolic_lea(site, text):
    """A single global immediate and an independently allocated pointer result."""
    op, src, dst = binary(text, space_before=True)
    if (op != "leaq" or src != "${1:c}(%rip)" or dst not in ("$0", "${0:q}")
            or any(c.isspace() and c not in " \t" for c in text)):
        return None
    require("x32" not in site["triple"] and "ilp32" not in site["triple"])
    require(site["flags"] in ([], ["sideeffect"]))
    require(site["signature"] == "ptr" and site.get("result"))
    clobbers = site["clobbers"]
    require(len(set(clobbers)) == len(clobbers))
    require(set(clobbers) <= {"memory", "flags", "dirflag", "fpsr", "cc"})
    require(site["constraints"] == "=r,i" + "".join(",~{" + c + "}" for c in clobbers))
    require(len(site["operands"]) == 1)
    arg = site["operands"][0]
    symbol = arg.rpartition("@")[2]
    require(templates.symbol(symbol, "$") and arg in ("ptr @" + symbol, "ptr nonnull @" + symbol))
    # Only the header is fixed. Never substitute the zero field for a resolved address.
    op = Case("x86_64", "leaq (%rip), %rcx", kind="symbolicLea")
    return [([op], dict(fallthrough=True, compiler_barrier="memory" in clobbers,
                        symbol=symbol, relocation="external", register_binding="external"))]


def _ea_uses(ea: str, reg: str) -> bool:
    """Whether an effective address reads `reg` as its base or index."""
    return bool(reg) and (f"base := some .{reg}" in ea or f"index := some .{reg}" in ea)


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
            # The destination address must be bound before the source register
            # is updated. Until the model and the certificate agree on the
            # pre-state address, reject a source register that also forms
            # the address (the LockedAtomic.supported exclusion).
            require(not (dst.address is not None and _ea_uses(dst.ea, src.reg)),
                    "aliased-xadd")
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
    lock, text = unlock(text)
    parts = text.split(None, 1)
    require(len(parts) == 2, "unsupported")
    mnemonic, args = parts
    if not lock and mnemonic in ("lea", "leaq"):
        return rip_lea(site, args)
    if not lock and mnemonic in ("mov", "movb", "movw", "movl", "movq"):
        _, src, dst = binary(text, space_before=True)
        if (src.startswith(("%fs:", "%gs:")) and displacement(src[4:])
                and dst in ("$0", "${0:b}", "${0:w}", "${0:k}", "${0:q}")):
            return segment_read(site, mnemonic, (src[1:3], src[4:], placeholder(dst)[1]))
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
    if not any(placeholder(token.removeprefix("%gs:").removeprefix("%fs:"))
               or token.startswith("$$") for token in tokens):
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
    if arm_number(token):
        return token[0], int(token[1:])
    i, view, c = slot(token, site)
    require(c == "r" and i < 31 and view in (None, "x", "w"))
    return view or "x", i


def arm(site, text):
    if text == "nop":
        return Case("aarch64", text)
    op, _, option = text.partition(" ")
    if (op in ("dmb", "dsb") and (option in ("sy", "st", "ld") or
            option[:3] in ("ish", "osh", "nsh") and option[3:] in ("", "ld", "st"))
            or text in ("isb", "isb sy") or op == "msr" and option.partition(",")[0] in ("daifset", "daifclr")
            and option.partition(",")[2].lstrip() == "#2"):
        return Case("aarch64", text, reason=text.split()[0])
    if asm_kind(site) == "armLse":
        if text.split(None, 2)[:2] == [".arch_extension", "lse"]:
            text = text.split(None, 2)[-1]
        op, args = text.split(None, 1)
        *regs, mem = (arg.strip() for arg in args.split(","))
        require(len(regs) == (1 if op.startswith("st") else 2))
        if mem.startswith("[x") and mem.endswith("]") and arm_number(mem[1:-1]):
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


def port_case(site, body):
    """Canonical scalar AT&T forms with an accumulator and an N/DX port."""
    op, left, right = binary(body)
    direction, suffix = op[:-1], op[-1:]
    if (direction not in ("in", "out") or suffix not in ("b", "w", "l") or not left or not right
            or any(c.isspace() for c in left + right)):
        return None
    reading = direction == "in"
    width, reg, slot = {"b": ("byte", "%al", "${0:b}"),
                        "w": ("word", "%ax", "${0:w}"),
                        "l": ("dword", "%eax", "$0")}[suffix]
    require((left, right) == (("${1:w}", slot) if reading else (slot, "${1:w}")))
    ty = f"i{SIZES[suffix]}"
    require(site["signature"] == (ty if reading else "void"))
    require(bool(site["result"]) if reading else site["result"] is None)
    expected = ["i16"] if reading else [ty, "i16"]
    for arg, kind in zip(site["operands"], expected, strict=True):
        require(scalar(arg, kind))
    cs = site["constraints"].split(",")
    require(cs[0] == ("={ax}" if reading else "{ax}") and cs[1] in ("N{dx}", "{dx}"))
    require(cs[2:] == ["~{" + c + "}" for c in site["clobbers"]])
    # The N alternative permits an immediate byte. Linked bytes and the
    # actual DX/accumulator allocation still need a binding.
    value = site["operands"][-1].split()[1]
    port, immediate = "%dx", "none"
    if cs[1] == "N{dx}" and value.isdecimal() and int(value) < 256:
        port, immediate = f"${int(value)}", f"some {int(value)}"
    operands = f"{port}, {reg}" if reading else f"{reg}, {port}"
    action = "input" if reading else "output"
    op = f"⟨.{action}, .{width}, {immediate}⟩"
    return Case("x86_64", f"{direction}{suffix} {operands}", op, kind="portIO")


def cpuid_case(site):
    """All four destination registers must be outputs or explicit clobbers."""
    require(site["flags"] in ([], ["sideeffect"]) and site.get("result"))
    cs = site["constraints"].split(",")
    regs = ("ax", "bx", "cx", "dx")
    outputs = [reg for reg in regs if "={" + reg + "}" in cs]
    require("ax" in outputs)
    ty = "i32" if len(outputs) == 1 else "{ " + ", ".join(["i32"] * len(outputs)) + " }"
    require(site["signature"] == ty)
    clobbers = site["clobbers"]
    missing = {"e" + reg for reg in regs if reg not in outputs}
    require(len(clobbers) == len(set(clobbers)))
    require(set(clobbers) - {"memory", "flags", "cc", "dirflag", "fpsr"} == missing)
    args = site["operands"]
    require(len(args) in (1, 2))
    for arg in args:
        require(scalar(arg, "i32", 32))
    inputs = cs[len(outputs):len(outputs) + len(args)]
    for token, reg in zip(inputs, ("ax", "cx")):
        require(token == "{" + reg + "}" or
                (reg in outputs and token == str(outputs.index(reg))))
    require(cs == ["={" + reg + "}" for reg in outputs] + inputs +
            ["~{" + c + "}" for c in clobbers] and len(inputs) == len(args))
    return Case("x86_64", "cpuid", kind="cpuid")


# Text form, canonical operands, register constraints, result and input types.
REGISTER_OPS = {
    ".byte 0xf, 0x1, 0xe8": ("serialize", "serialize", [], "void", []),
    "xgetbv": ("xgetbv", "xgetbv", ["={ax}", "={dx}", "{cx}"], "{ i32, i32 }", ["i32"]),
    **{f"{op} $1": (op, f"{op}q %rcx", ["={@ccc}", "=r"], "{ i8, i64 }", [])
       for op in ("rdrand", "rdseed")},
    **{f"{op} $0": (op, f"{op}q %rcx", ["=r"], "i64", [])
       for op in ("rdfsbase", "rdgsbase", "str")},
    **{f"{op} $0": (op, f"{op}q %rcx", ["r"], "void", ["i64"])
       for op in ("wrfsbase", "wrgsbase")},
    # MOV r32, Sreg zero-extends the selector. Loads of a segment stay open.
    **{f"movl %{seg},${{0:k}}": (f"readSegment .{seg}", f"movl %{seg}, %ecx",
                                ["=r"], "i64", [])
       for seg in ("es", "ds", "fs", "gs")},
}


def register_case(site, body):
    """Instructions with register effects only and their exact LLVM interface."""
    if body not in REGISTER_OPS:
        return None
    op, asm, constraints, signature, inputs = REGISTER_OPS[body]
    clobbers = site["clobbers"]
    require(site["flags"] == ["sideeffect"] and site["signature"] == signature)
    require(set(clobbers) <= {"memory", "flags", "cc", "dirflag", "fpsr"})
    require(site["constraints"] == ",".join(constraints + ["~{" + c + "}" for c in clobbers]))
    require(bool(site.get("result")) == (signature != "void"))
    for arg, ty in zip(site["operands"], inputs, strict=True):
        require(scalar(arg, ty))
    return Case("x86_64", asm, "." + op, kind="platformRegister")


def counter_paths(site, text):
    """Check complete counter paths and the shared fixed-register interface."""
    sections = [templates.operations(s) for s in templates.split_sections(text)]
    # A replacement may change ECX only with an explicit clobber. A PMC
    # selector is an input, so it must not be shared with that clobber.
    pmc = sections == [["rdpmc"]]
    clobbers = site["clobbers"]
    require(site["flags"] == ["sideeffect"] and site.get("result"))
    sig = site["signature"]
    left, _, right = sig[1:-1].strip().partition(",")
    require(sig.startswith("{") and sig.endswith("}") and left in ("i32", "i64") and right.lstrip() == left)
    require(set(clobbers) <= {"memory", "flags", "cc", "dirflag", "fpsr", "ecx", "rcx"})
    constraints = "={ax},={dx}"
    if pmc:
        require(not {"ecx", "rcx"}.intersection(clobbers))
        require(len(site["operands"]) == 1 and typed(site["operands"][0], "i32"))
        constraints += ",{cx}"
    else:
        require(not site["operands"])
    require(site["constraints"] == constraints + "".join(",~{" + c + "}" for c in clobbers))
    paths = []
    for ops in sections:
        require(pmc or ops in (["rdtsc"], ["rdtscp"], ["lfence", "rdtsc"]))
        if ops[-1] == "rdtscp":
            require({"ecx", "rcx"}.intersection(clobbers))
        case = Case("x86_64", "\n".join(ops), ops[-1], kind="counter")
        edge = dict(platform="rdpmc" if pmc else "timestamp", response="external",
                    exception_delivery="external", compiler_barrier="memory" in clobbers,
                    operations=ops, ordering="external")
        if len(sections) > 1:
            edge["selection"] = "external"
        paths.append(([case], edge))
    return paths


def msr_status_case(site, body):
    """Successful transfer and status clear, with a separate fault exit."""
    _, code = templates.labelled(body)
    msr, rest = instruction_pair(code)
    if msr not in ("rdmsr", "wrmsr"):
        return None
    clear, _, rest = rest.partition("\n")
    op, src, dst = binary(clear.rstrip())
    if op not in ("xor", "xorl") or src != "$0" or dst != "$0":
        return None
    rest = rest.strip()
    label, _, table = rest.partition("\n")
    if label.endswith(":") and decimal(label[:-1]):
        rest = table.strip()
    require(not rest or templates.integer_table(rest))
    require(site["flags"] == ["sideeffect"] and site["result"])
    clobbers = site["clobbers"]
    require(set(clobbers) <= {"memory", "flags", "cc", "dirflag", "fpsr"})
    require("flags" in clobbers or "cc" in clobbers)
    if msr == "rdmsr":
        constraints, nargs, reg = "=r,={ax},={dx},{cx}", 1, "%esi"
        require(site["signature"] in ("{ i32, i32, i32 }", "{ i32, i64, i64 }"))
    else:
        constraints, nargs, reg = "={ax},{cx},0,{dx}", 3, "%eax"
        require(site["signature"] == "i32")
    require(site["constraints"] == constraints + "".join(",~{" + c + "}" for c in clobbers))
    require(len(site["operands"]) == nargs and
            all(typed(arg, "i32") for arg in site["operands"]))
    direction = ".read" if msr == "rdmsr" else ".write"
    return Case("x86_64", f"{msr}\nxorl {reg}, {reg}", direction, kind="msrStatus")


def debug_case(site, body):
    """Long-mode register transfers only. DR4/5 depend on CR4.DE."""
    transfer = register_transfer(body, ("%db", "%dr"), "012367")
    if not transfer:
        return None
    read, number = transfer
    clobbers = site["clobbers"]
    require(len(clobbers) == len(set(clobbers)))
    require(set(clobbers) <= {"flags", "cc", "dirflag", "fpsr", "memory"})
    require("flags" in clobbers or "cc" in clobbers)
    require(site["constraints"] == ("=r" if read else "r") +
            "".join(",~{" + c + "}" for c in clobbers))
    if read:
        require(site["flags"] in ([], ["sideeffect"]))
        require(site["signature"] == "i64" and site["result"] and not site["operands"])
        return Case("x86_64", f"movq %dr{number}, %rcx", f"(.read .dr{number})", kind="readDR")
    require(site["flags"] == ["sideeffect"])
    require(site["signature"] == "void" and site["result"] is None)
    require(len(site["operands"]) == 1 and typed(site["operands"][0], "i64"))
    return Case("x86_64", f"movq %rcx, %dr{number}", f"(.write .dr{number})", kind="writeDR")


def syscall_number(site):
    """One i64 accumulator input, either tied to output zero or fixed to RAX."""
    fields = site["constraints"].split(",")
    inputs = fields[1:1 + len(site["operands"])]
    slots = [i for i, c in enumerate(inputs) if c in ("0", "{ax}", "{rax}")]
    require(fields[0] in ("={ax}", "={rax}") and len(slots) == 1)
    return slots[0]


def syscall_case(site):
    """Distinct fixed-register arguments and explicit architectural clobbers."""
    clobbers = site["clobbers"]
    require({"rcx", "r11"} <= set(clobbers) <=
            {"rcx", "r11", "memory", "cc", "dirflag", "fpsr", "flags"})
    require(len(set(clobbers)) == len(clobbers))
    require(site["signature"] == "i64" and site.get("result"))
    args = site["operands"]
    fields = site["constraints"].split(",")
    inputs = fields[1:1 + len(args)]
    number = syscall_number(site)
    require(fields[1 + len(args):] == ["~{" + c + "}" for c in clobbers])
    regs = set()
    for i, (constraint, value) in enumerate(zip(inputs, args, strict=True)):
        if i == number:
            require(value.startswith("i64 "))
            if constraint != "0":
                # For the new fixed inputs, accept only integer literals or SSA names.
                require(scalar(value, "i64"))
        else:
            require(constraint.startswith("{") and constraint.endswith("}"))
            reg = constraint[1:-1]
            name = reg.removeprefix("r")
            if name not in ("bx", "dx", "si", "di", "bp"):
                require(reg in ("r8", "r9", "r10", "r12", "r13", "r14", "r15"))
                name = reg
            require(typed(value, "i8", "i16", "i32", "i64", "ptr"))
            require(name not in regs)
            regs.add(name)
    return Case("x86_64", "syscall", ".enter", kind="syscall")


def broadcast_op(body):
    if body in ("invlpgb", "tlbsync"):
        return body
    op, args = split_op(body)
    fields = [v.strip().lower() for v in args.split(",")]
    if (op == ".byte" and len(fields) == 3 and fields[0] in ("0xf", "0x0f")
            and fields[1] in ("0x1", "0x01")):
        return {"0xfe": "invlpgb", "0xff": "tlbsync"}.get(fields[2])


def broadcast_case(site, op):
    """Implicit long-mode descriptor registers, with no invented memory clobber."""
    clobbers = site["clobbers"]
    args = site["operands"]
    inputs = ["{ax}", "{cx}", "{dx}"] if op == "invlpgb" else []
    if (site["flags"] != ["sideeffect"] or site["signature"] != "void"
            or site["result"] is not None or len(args) != len(inputs)
            or len(set(clobbers)) != len(clobbers)
            or set(clobbers) - {"cc", "dirflag", "fpsr", "flags", "memory"}
            or site["constraints"] != ",".join(inputs + ["~{" + c + "}" for c in clobbers])):
        return None
    for arg, width in zip(args, (64, 32, 32)):
        if not scalar(arg, f"i{width}", width):
            return None
    return Case("x86_64", op, "." + op, kind=op)


def privilege_case(site, text):
    """Successful long-mode paths, with explicit register and clobber checks."""
    # An AT&T comment consumes the rest of its line. Never discard directives.
    body = uncomment(text).strip()
    if body == "syscall":
        return syscall_case(site)
    if op := broadcast_op(body):
        return broadcast_case(site, op)
    if status := msr_status_case(site, body):
        return status
    if debug := debug_case(site, body):
        return debug
    if body == "cpuid":
        return cpuid_case(site)
    if register_op := register_case(site, body):
        return register_op
    mnemonic, operand = split_op(body)
    desc = mnemonic.removesuffix("q")
    if desc in ("lgdt", "sgdt", "lidt", "sidt") and operand == "$0":
        load = desc.startswith("l")
        clobbers = site["clobbers"]
        require(site["flags"] == ["sideeffect"] and site["signature"] == "void")
        require(site["result"] is None and len(site["operands"]) == 1)
        require(set(clobbers) <= {"memory", "flags", "cc", "dirflag", "fpsr"})
        require(site["constraints"] == ("*m" if load else "=*m") +
                "".join(",~{" + c + "}" for c in clobbers))
        require(pointer(site["operands"][0], prefixes="@%", opaque=True))
        op = "load" if load else "store"
        return Case("x86_64", f"{desc}q (%rsi)", f"(.{op} .{desc[1:]})",
                    kind="descriptor")
    first, second = instruction_pair(body)
    save = (first in ("pushf", "pushfq")
            and split_op(second) in (("pop", "$0"), ("popq", "$0")))
    invalidate = (mnemonic, operand) == ("invlpg", "($0)")
    port = port_case(site, body)
    halt = body == "hlt" or (first, second) == ("sti", "hlt")
    if not (save or invalidate or port or halt or body in ("swapgs", "rdpkru", "wrpkru")):
        return None
    clobbers = site["clobbers"]
    require(site["flags"] == ["sideeffect"])
    require(set(clobbers) <= {"memory", "flags", "cc", "dirflag", "fpsr"})
    if port:
        return port
    if body in ("rdpkru", "wrpkru"):
        reading = body == "rdpkru"
        expected = "={ax},={dx},{cx}" if reading else "{ax},{cx},{dx}"
        require(site["constraints"] == expected + "".join(",~{" + c + "}" for c in clobbers))
        args = site["operands"]
        if reading:
            require(site["signature"] == "{ i32, i32 }" and site["result"] and args == ["i32 0"])
        else:
            require(site["signature"] == "void" and site["result"] is None)
            require(len(args) == 3 and args[1:] == ["i32 0", "i32 0"])
            require(scalar(args[0], "i32", 32))
        return Case("x86_64", body, "." + body, kind=body)
    if not halt:
        require("memory" in clobbers)
    if halt or body == "swapgs":
        require(site["signature"] == "void" and site["result"] is None and not site["operands"])
        require(site["constraints"] == ",".join("~{" + c + "}" for c in clobbers))
        if halt and first == "sti":
            return Case("x86_64", "sti\nhlt", kind="stiHlt")
        return Case("x86_64", body, kind=body)
    require(site["constraints"] == ("=r" if save else "r") +
            "".join(",~{" + c + "}" for c in clobbers))
    if save:
        require(site["signature"] == "i64" and site.get("result") and not site["operands"])
        return Case("x86_64", "pushfq\npopq %rcx", kind="saveFlags")
    require(site["signature"] == "void" and site.get("result") is None)
    require(len(site["operands"]) == 1 and typed(site["operands"][0], "i64", "ptr"))
    return Case("x86_64", "invlpg (%rsi)", kind="invlpg")


def test_byte(site):
    """One indirect byte input and a direct condition-code result."""
    require(not any(s in site["triple"].lower() for s in ("x32", "ilp32")))
    require(set(site["flags"]) <= {"sideeffect", "alignstack"})
    require(site["signature"] == "i8" and site.get("result"))
    clobbers = site["clobbers"]
    require(len(set(clobbers)) == len(clobbers))
    require(set(clobbers) <= {"memory", "dirflag", "fpsr", "flags", "cc"})
    cs = site["constraints"].split(",")
    require(cs[0] in ("={@ccz}", "={@ccnz}"))
    require(cs[1:] == ["*m", "i"] + ["~{" + c + "}" for c in clobbers])
    require(len(site["operands"]) == 2)
    address, value = site["operands"]
    require(pointer(address, "i8"))
    ty, _, literal = value.partition(" ")
    require(ty in ("i8", "i16", "i32", "i64") and decimal(literal) and len(literal) <= 3)
    mask = int(literal)
    require(mask < 256)
    printed = mask if mask < 128 else mask - 256
    cc = "nz" if cs[0] == "={@ccnz}" else "z"
    return Case("x86_64", f"testb ${printed}, (%rsi)", f"Solver.Certificate.TestByte.op .rsi 0 {mask}",
                exact_decode=True, test_byte=(mask, cc))


def implicit_cmpxchg(site):
    """The result, indirect destination, accumulator and source must agree."""
    require(site.get("kind") == "x86LockCmpxchg" and site.get("result"))
    require(not any(s in site["triple"].lower() for s in ("x32", "ilp32")))
    flags, clobbers = site["flags"], site["clobbers"]
    require(len(set(flags)) == len(flags) and set(flags) <= {"sideeffect", "alignstack"})
    require(len(set(clobbers)) == len(clobbers))
    require("memory" in clobbers and set(clobbers) <= {"memory", "dirflag", "fpsr", "flags", "cc"})
    require(site["constraints"].split(",") ==
            ["={ax}", "=*m", "{ax}", "r"] + ["~{" + c + "}" for c in clobbers])
    ty = site["signature"]
    suffix = {"i8": "b", "i16": "w", "i32": "l", "i64": "q"}.get(ty)
    require(suffix and len(site["operands"]) == 3)
    address, old, new = site["operands"]
    require(pointer(address, ty, "%@"))
    bits = SIZES[suffix]
    for value in (old, new):
        require(scalar(value, ty, bits, max_digits=20))
    case = x86(site, f"lock cmpxchg{suffix} $3, $1")
    return replace(case, cmpxchg_size="d" if suffix == "l" else suffix)


def lower(site):
    """Return a canonical instruction or a reason for leaving the site open."""
    if site["callbr"] or site.get("successors"):
        return "callbr"
    # Match the compiler-barrier boundary. Empty statements with inputs
    # still carry an operand dependency that the identity proof omits.
    if asm_kind(site) == BARRIER:
        clobbers = ",".join("~{" + c + "}" for c in site["clobbers"])
        if (site["signature"] == "void" and site.get("result") is None and not site["operands"]
                and not site["text"].strip(" \t\r\n")
                and site["constraints"] == clobbers and site.get("kind") == BARRIER):
            return BARRIER
        return "empty-with-operands"
    if "inteldialect" in site["flags"]:
        return "dialect"
    arch = site["triple"].partition("-")[0]
    raw = asm_text(site)
    # Trim only ASCII whitespace. Python's Unicode strip() also discards
    # bytes such as \xa0, which would erase a non-assembler byte from the
    # template and let a malformed site discharge as the stripped text.
    text = raw.strip(" \t\r\n").rstrip(";").strip(" \t\r\n")
    if text != text.strip():
        return "whitespace"
    # Case matters for operand modifiers. Do not fold a distinct modifier
    # into the supported grammar while normalizing mnemonics.
    for part in text.split("${")[1:]:
        index, _, rest = part.partition(":")
        if decimal(index) and rest[1:2] == "}" and "A" <= rest[0] <= "Z":
            return "modifier"
    text = text.lower()
    if not text:
        return "empty-other"
    if any((header := templates.section_header(item.strip())) and header[1] == '"ax"'
           for line in uncomment(text).splitlines() for item in line.split(";")):
        return "alternatives"
    try:
        if arch == "aarch64":
            return arm(site, text)
        if arch != "x86_64":
            return "target"
        for token in words(text):
            if token in ("rdmsr", "wrmsr", "cli", "sti", "mfence", "sfence", "lfence", "%cr"):
                return "control-register" if token == "%cr" else token
        if split_op(text)[0] in ("call", "callq") and len(text.split()) > 1:
            return "call"
        if text == "nop":
            return Case(arch, text, ".nop none")
        single = raw.strip(" \t").lower()
        horizontal = all(not c.isspace() or c in " \t" for c in single)
        if horizontal and binary(single, space_before=True) == ("testb", "$2", "$1"):
            return test_byte(site)
        locked, rest = unlock(single)
        if horizontal and locked and binary(rest, space_before=True) == ("cmpxchg", "$3", "$1"):
            try:
                return implicit_cmpxchg(site)
            except Unsupported:
                return "implicit-width"
        if text.split(None, 2)[:2] == ["lock", "cmpxchg16b"] and len(text.split()) > 2:
            return "cmpxchg16b"
        return x86(site, text)
    except Unsupported as exc:
        return str(exc)


def transfer(op):
    # Resolve a forward local label in a real object. The checked transition
    # is parametric in the linked displacement as well as the concrete sample.
    if op == "callq":
        return Case("x86_64", "callq 16", ".call (.rel 16)", "t.getReg .q .rsp = 504 ∧ t.readMem .q 504 = 5",
                    kind="directCall")
    if op == "jmp":
        return Case("x86_64", "jmp 16", ".jmp (.rel 16)", kind="jump")
    if op in ("jne", "je"):
        return Case("x86_64", op + " 16", f".jcc .{op[1:]} 16", kind="conditional")
    if op.startswith("testb "):
        value = int(op.split("$")[1].split(",")[0])
        printed = value if value < 128 else value - 256
        return Case("x86_64", f"testb ${printed}, 256", f".bin .test .b (.mem {{disp := 256}}) (.imm {value})",
                    "t.flags.zf = " + str((value & MEM_VALUE) == 0).lower(), 256,
                    f"""let z := Value.trunc .b (u.readOperand .b nr (.mem {{disp := 256}}) &&& u.readOperand .b nr (.imm {value}))
    let (af, v) := u.undefBit
    X86.step INSTR u = (v.setFlags (Flags.logic .b z af u.flags)).setRip nr := rfl""")
    raise Unsupported("branch")


def system_case(site, text):
    cs = [c for c in site["constraints"].split(",") if c and not c.startswith("~")]
    args = list(templates.inputs(site).values())
    sig = site["signature"]
    if text in ("cli", "sti"):
        require(not cs and sig == "void" and site["result"] is None)
        return Case("x86_64", text, "." + text, kind="system")
    if text in ("rdmsr", "wrmsr"):
        if text == "rdmsr":
            require(cs == ["={ax}", "={dx}", "{cx}"] and sig in ("{ i32, i32 }", "{ i64, i64 }"))
        else:
            require(cs == ["{cx}", "{ax}", "{dx}"] and sig == "void")
        require(all(a.startswith(("i32 ", "i64 ")) for a in args))
        return Case("x86_64", text, "." + text, kind="system")
    transfer = register_transfer(text, ("%cr",), "02348")
    if transfer and transfer[0]:
        require(cs == ["=r"] and sig == "i64")
        return Case("x86_64", f"movq %cr{transfer[1]}, %rcx", f".readCR .cr{transfer[1]}", kind="system")
    if transfer:
        require((cs == ["r"] and sig == "void") or (cs == ["=r", "0"] and sig == "i64"))
        require(args[0].startswith("i64 "))
        return Case("x86_64", f"movq %rcx, %cr{transfer[1]}", f".writeCR .cr{transfer[1]}", kind="system")
    raise Unsupported("system")


def alternative(site, text):
    if text == "lfence":
        return Case("x86_64", text, ".hintop .lfence")
    op, src, dst = binary(text)
    if op in ("popcntl", "popcntq") and (src, dst) == ("$2", "$0"):
        require(site["constraints"].split(",")[:3] == ["={ax}", "={rsp}", "{di}"])
        return x86(site, "popcntq %rdi, %rax" if op == "popcntq" else "popcntl %edi, %eax")
    if op == "movq" and position(src) is not None and dst == "$0":
        require(site["constraints"].startswith("=r,") and site["signature"] in ("i64", "ptr"))
        v = templates.immediate(site, position(src))
        require(2**31 <= v < 2**63)
        dst, src = register("cx", "q", 3), Operand(f"${v}", f"(.imm {v})", v)
        return Case("x86_64", f"movabsq ${v}, %rcx", f".mov .q {dst.term} {src.term}",
                    f"t.getReg .q .rcx = {v}", law=effect("mov", ".q", dst, src))
    raise Unsupported("alternative")


def divider_clear(site, text):
    """An input-only 32-bit DIV of 0:0 by 1, used to overwrite divider state.

    The constraints declare no output. The literal operands make the quotient
    and remainder equal the EAX and EDX inputs. Other operands are rejected.
    """
    require(split_op(text) == ("div", "$2"))
    require(site["flags"] == ["sideeffect"] and site["signature"] == "void")
    require(site["result"] is None)
    clobbers = site["clobbers"]
    require(set(clobbers) <= {"flags", "cc", "dirflag", "fpsr", "memory"})
    require({"flags", "cc"} & set(clobbers))
    require(site["constraints"].split(",") ==
            ["{ax}", "{dx}", "r"] + ["~{" + c + "}" for c in clobbers])
    require(templates.inputs(site) == {0: "i32 0", 1: "i32 0", 2: "i32 1"})
    code = "⟨.div, false, .rcx⟩"
    return Case("x86_64", "divl %ecx", code, kind="wide")


def access_paths(site, text):
    """One flag operation, optionally replaced by an empty executable path."""
    sections = [templates.operations(s) for s in templates.split_sections(text)]
    op, = {instruction for ops in sections for instruction in ops}
    require(op in ("stac", "clac") and all(len(ops) <= 1 for ops in sections))
    require(site["flags"] == ["sideeffect"] and site["signature"] == "void")
    require(site["result"] is None and not site["operands"])
    clobbers = site["clobbers"]
    require(set(clobbers) <= {"memory", "flags", "cc", "dirflag", "fpsr"})
    require(site["constraints"] == ",".join("~{" + c + "}" for c in clobbers))
    memory = "memory" in clobbers
    require(memory or all(sections))
    case = Case("x86_64", op, kind="accessFlag")
    paths = []
    for ops in sections:
        edge = dict(fallthrough=True, compiler_barrier=memory)
        if len(sections) > 1:
            edge.update(patch_selection="external", padding="external")
        if ops:
            edge.update(platform=op, feature="SMAP", exception_delivery="external")
        else:
            edge["machine_lemma"] = "Solver.Isa.marked_empty"
        paths.append(([case] if ops else [], edge))
    return paths


def repeat_store(site, suffix):
    """Long-mode implicit RAX, tied RDI and RCX, with a memory clobber."""
    require(site["flags"] == ["sideeffect"] and site.get("result"))
    require(site["signature"] == "{ ptr, i64 }")
    clobbers = site["clobbers"]
    require("memory" in clobbers and len(clobbers) == len(set(clobbers)))
    require(set(clobbers) <= {"memory", "flags", "cc", "dirflag", "fpsr"})
    require(site["constraints"].split(",") == ["={di}", "={cx}", "{ax}", "0", "1"] +
            ["~{" + c + "}" for c in clobbers])
    value, dest, count = site["operands"]
    require(dest.startswith("ptr ") and identifier(dest[4:]))
    for arg, bits in ((value, SIZES[suffix]), (count, 64)):
        require(scalar(arg, f"i{bits}", bits))
    acc = {"b": "al", "w": "ax", "l": "eax", "q": "rax"}[suffix]
    size = "d" if suffix == "l" else suffix
    asm = f"rep stos{suffix} %{acc}, %es:(%rdi)"
    case = Case("x86_64", asm, f".repstrop .rep .stos .{size}", kind="repeatStore")
    return [([case], dict(operand_bytes=SIZES[suffix] // 8, compiler_barrier=True,
                          memory_view="virtual", access="external", address_binding="external",
                          fault_gate="external", interrupt_interleaving="external"))]


def string_move(site, suffix):
    """One MOVS element with RDI and RSI tied to early-clobber outputs."""
    require(site["flags"] == ["sideeffect"] and site.get("result"))
    require(site["signature"] == "{ ptr, ptr }")
    clobbers = site["clobbers"]
    require("memory" in clobbers and len(clobbers) == len(set(clobbers)))
    require(set(clobbers) <= {"memory", "flags", "cc", "dirflag", "fpsr"})
    require(site["constraints"].split(",") == ["=&{di}", "=&{si}", "0", "1"] +
            ["~{" + c + "}" for c in clobbers])
    require(len(site["operands"]) == 2 and all(
        arg.startswith("ptr ") and identifier(arg[4:]) for arg in site["operands"]))
    size = "." + ("d" if suffix == "l" else suffix)
    width = SIZES[suffix] // 8
    # DF stays a premise of the state. The theorem covers both directions.
    law = f"X86.step INSTR u = (X86.stringIter .movs {size} u).setRip nr := rfl"
    case = Case("x86_64", f"movs{suffix} (%rsi), %es:(%rdi)", f".strop .movs {size}",
                f"t.readMem {size} 6 = 86 ∧ t.regs.get .rsi = {width} ∧ "
                f"t.regs.get .rdi = {6 + width}", law=law)
    return [([case], dict(fallthrough=True, operand_bytes=width, compiler_barrier=True,
                          memory_view="virtual", access="external", address_binding="external",
                          fault_gate="external"))]


def arithmetic_case(site, text):
    """Tied integer accumulators with register and nonnegative immediate sources."""
    ty = site["signature"]
    if ty not in ("i32", "i64") or not site.get("result"):
        return None
    suffix = "q" if ty == "i64" else "l"
    parts = text.replace(";", "\n").split("\n")
    first, args = split_op(parts[0])
    if not args or first[:-1] not in (*BIN, "adc") or first[-1] not in "lq":
        return None
    clobbers = site["clobbers"]
    require(len(set(clobbers)) == len(clobbers))
    require(set(clobbers) <= {"memory", "cc", "flags", "fpsr", "dirflag"})
    require(site["constraints"].split(",") ==
            ["=r", "r", "0"] + ["~{" + c + "}" for c in clobbers])
    args = templates.inputs(site)
    require(all(scalar(arg, ty) for arg in args.values()))
    dst, src = (register(r, suffix, 0) for r in REGS[:2])
    asm, rows = [], []
    uses_input = False
    for part in parts:
        mnemonic, source, target = binary(part.strip(), space_before=True)
        op = mnemonic[:-1]
        require(op in (*BIN, "adc") and mnemonic[-1] == suffix and target == "$0")
        if source == "$1":
            value, term = src.text, f".reg .{src.reg}"
            uses_input = True
        else:
            require(source.startswith("$$") and integer_literal(source[2:]) and not source.startswith("$$0X"))
            n = int(source[2:], 0)
            require(n < 2**31)
            value, term = f"${n}", f".{'short' if n < 128 else 'imm'} {n}"
        asm.append(f"{op}{suffix} {value}, {dst.text}")
        rows.append(f"⟨{str(suffix == 'q').lower()}, .{op}, .{dst.reg}, {term}⟩")
    require(uses_input)
    return Case("x86_64", "\n".join(asm), "[" + ", ".join(rows) + "]", kind="arithmetic")


def literal_case(site, text):
    """Register immediate followed by a unary operation on the same output."""
    first, second = instruction_pair(text)
    mov, source, target = binary(first)
    unary, dest = split_op(second)
    suffix = unary[-1:] if unary.endswith(("l", "q")) else ""
    op = unary.removesuffix(suffix)
    invert = source.startswith("$$~")
    token = source[3 if invert else 2:]
    if (mov not in ("mov", "movl", "movabsq") or not source.startswith("$$")
            or not integer_literal(token) or target != "$0" or op not in UNARY or dest != "$0"):
        return None
    require(site["result"] and not site["operands"] and site["signature"] in ("i32", "i64"))
    clobbers = site["clobbers"]
    require(set(clobbers) <= {"cc", "flags", "dirflag", "fpsr", "memory"})
    require(op == "not" or {"cc", "flags"}.intersection(clobbers))
    output, *rest = site["constraints"].split(",")
    require(output in ("=r", "=&r") and rest == ["~{" + c + "}" for c in clobbers])
    wide = site["signature"] == "i64"
    size, reg, tag = (64, "%rcx", "q") if wide else (32, "%ecx", "l")
    # For 64 bits require the explicit immediate form. The short MOV
    # sign-extends imm32 and must not be assigned a ten-byte instruction.
    require((mov == "movabsq") == wide and suffix in ("", tag))
    value = int(token, 0)
    require(value < 1 << size)
    if invert:
        value = (1 << size) - 1 - value
    printed = value - (1 << 64) if wide and value >= 1 << 63 else value
    mnemonic = "movabsq" if wide else "movl"
    asm = f"{mnemonic} ${printed}, {reg}\n{op}{tag} {reg}"
    return Case("x86_64", asm, f"{str(wide).lower()} .rcx {value} .{op}",
                kind="literal", lengths=(10, 3) if wide else (5, 2))


def compare_case(site, text):
    """Two register instructions with explicit ties and independent widths."""
    first, second = instruction_pair(text)
    cmp_op, rhs, lhs = binary(first)
    op, source, dest = binary(second)
    right, left, src = map(position, (rhs, lhs, source))
    if (cmp_op != "cmp" or op not in ("cmove", "cmova", "sbb") or dest != "$0"
            or None in (right, left, src)):
        return None
    clobbers = site["clobbers"]
    require(set(clobbers) <= {"cc", "flags", "dirflag", "fpsr", "memory"})
    require("cc" in clobbers or "flags" in clobbers)
    require(site["result"] and site["signature"] in ("ptr", "i64"))
    args = templates.inputs(site)
    constraints = site["constraints"].split(",")
    cs = constraints[:1 + len(args)]
    require(cs[0] == "=r" and constraints[len(cs):] == ["~{" + c + "}" for c in clobbers])
    require(all(split_op(a)[0] in ("i32", "i64", "ptr") and split_op(a)[1] for a in args.values()))
    types = {i: a.split()[0] for i, a in args.items()}
    # Materialize register-or-immediate inputs in distinct canonical GPRs.
    # A tied input supplies the previous destination value to CMOV.
    if op == "sbb":
        require(src == 0 and left != 0 and cs[-1] != "0" and site["signature"] == "i64")
        require(set(args) == {left, right})
    else:
        require(src != 0 and cs[-1] == "0" and types[len(cs)-1] == site["signature"])
        require(set(args) == {left, right, src, len(cs)-1} - {0})
        require(types[src] in ("i64", "ptr") and cs[src] == "r")
    require(left != right and 0 < right < len(REGS) and left < len(REGS) and src < len(REGS))
    require(cs[right] in ("r", "ir", "re") and (left == 0 or cs[left] == "r"))
    narrow = types[right] == "i32"
    require((types.get(left, site["signature"]) == "i32") == narrow)
    suffix, size = ("l", ".d") if narrow else ("q", ".q")
    lhs, rhs = (register(REGS[i], suffix, i + 3) for i in (left, right))
    source = register(REGS[src], "q", src + 3)
    if op == "sbb":
        consumer = ".mask"
        value = (1 << 64) - 1 if lhs.value < rhs.value else 0
    else:
        consumer = f"(.move .{op[4:]} .{source.reg})"
        take = lhs.value == rhs.value if op == "cmove" else lhs.value > rhs.value
        value = source.value if take else 3
    lengths = (2 if narrow else 3, 3 if op == "sbb" else 4)
    asm = f"cmp{suffix} {rhs.text}, {lhs.text}\n{op}q {source.text}, %rcx"
    code = f"⟨{size}, .{lhs.reg}, .{rhs.reg}, .rcx, {consumer}, {lengths[0]}, {lengths[1]}⟩"
    return Case("x86_64", asm, code, f"t.regs.get .rcx = {value}", kind="compare", lengths=lengths)


def wide_arithmetic(site, match):
    """One explicit source, an accumulator pair and exact input ties."""
    kind, suffix = match
    div = kind.endswith("div")
    ty = "i64" if suffix == "q" else "i32"
    require(site["result"] and site["signature"] == f"{{ {ty}, {ty} }}")
    cs = site["constraints"].split(",")
    clobbers = site["clobbers"]
    require(set(clobbers) <= {"flags", "cc", "dirflag", "fpsr", "memory"})
    require({"flags", "cc"} & set(clobbers))
    require(cs[:2] == ["={ax}", "={dx}"] and cs[2] in ("r", "rm"))
    ties = ["0", "1"] if div else ["0"]
    require(cs[3:] == ties + ["~{" + c + "}" for c in clobbers])
    require(all(split_op(x)[0] == ty and split_op(x)[1] for x in templates.inputs(site).values()))
    src = "%rcx" if suffix == "q" else "%ecx"
    code = f"⟨.{kind}, {str(suffix == 'q').lower()}, .rcx⟩"
    case = Case("x86_64", f"{kind}{suffix} {src}", code, kind="wide")
    edge = dict(fallthrough=True, compiler_barrier="memory" in clobbers,
                register_binding="external", source_form="register")
    if cs[2] == "rm":
        edge["memory_alternative"] = "external"
    if div:
        edge.update(fault="DE", exception_delivery="external")
    return [([case], edge)]


def fault_move(site, record):
    op, section, target, tag = record
    labels = templates.branch_targets(site)
    require(site["flags"] == ["sideeffect"] and len(labels) == 1 and target in labels)
    fall, fixup = site["successors"]
    require(fall != fixup)
    mnemonic, src, dst = binary(op, space_before=True)
    require(mnemonic[:-1] == "mov" and mnemonic[-1] in SIZES and {src, dst} == {"$0", "$1"})
    suffix, load = mnemonic[-1], src == "$1"
    width = SIZES[suffix]
    clobbers = site["clobbers"]
    require(len(set(clobbers)) == len(clobbers))
    require(set(clobbers) <= {"memory", "dirflag", "fpsr", "flags", "cc"})
    reg = "q" if suffix == "b" else "r"
    first = ("=" if load else "e" if width == 64 else "i") + reg
    require(site["constraints"].split(",") ==
            [first, "*m", "!i"] + ["~{" + c + "}" for c in clobbers])
    args = templates.inputs(site)
    require(pointer(args[1]))
    if load:
        require(site["signature"] == f"i{width}" and site.get("result"))
    else:
        require(site["signature"] == "void" and site.get("result") is None)
        require(scalar(args[0], f"i{width}", width) or width == 64 and
                (args[0] == "ptr null" or args[0].startswith("ptr ") and identifier(args[0][4:])))
    direction = "load" if load else "store"
    size = "d" if suffix == "l" else suffix
    mov = x86(site, op)
    case = Case(mov.arch, mov.asm, f"⟨.{direction}, .{size}⟩", mov.post, kind="faultMove")
    return [([case], dict(platform="faultMove", access=direction, width_bytes=width // 8,
                          successors=[fall, fixup], fallthrough=fall, fixup=labels[target],
                          section=section, tag=tag, permissions="external", recovery="external",
                          compiler_barrier="memory" in clobbers))]


def fault_access(site, record):
    """A faultable access that resumes at the next instruction either way."""
    op, section, tag, error = record
    prefix, rest = split_op(op)
    locked = prefix == "lock"
    mnemonic, src, dst = binary(rest if locked else op)
    load = (not locked and mnemonic in ("mov", "movb", "movw", "movl", "movq")
            and (src, dst) == ("$1", "$0"))
    kind, suffix = mnemonic[:-1], mnemonic[-1:]
    rmw = (kind in (("xadd", "cmpxchg") if locked else ("xchg",))
           and suffix in ("l", "q") and src in ("$0", "$3") and dst == "$2")
    if not (load or rmw):
        return None
    require(site["flags"] == ["sideeffect"] and site.get("result"))
    clobbers = site["clobbers"]
    require(len(set(clobbers)) == len(clobbers))
    require(set(clobbers) <= {"memory", "dirflag", "fpsr", "flags", "cc"})
    args = templates.inputs(site)
    outputs = site["constraints"].split(",")
    if load:
        suffix = {"i8": "b", "i16": "w", "i32": "l", "i64": "q", "ptr": "q"}.get(site["signature"])
        require(suffix and mnemonic[3:] in ("", suffix) and error is None)
        shape, pointers = ["=q" if suffix == "b" else "=r", "*m"], (1,)
        canonical = f"mov{suffix} $1, $0"
    else:
        width = f"i{SIZES[suffix]}"
        require(site["signature"] == f"{{ {width}, {width} }}")
        if kind == "cmpxchg":
            shape, pointers = ["=r", "={ax}", "=*m", "r", "1", "0", "*m"], (2, 6)
            source, failed, values = "3", 0, (3, 4)
        else:
            shape, pointers = ["=r", "=r", "=*m", "0", "1", "*m"], (2, 5)
            source, failed, values = "0", 1, (3,)
        require(src[1:] == source and error == failed)
    require(outputs == shape + ["~{" + c + "}" for c in clobbers])
    require(all(pointer(args[i]) for i in pointers) and len({args[i] for i in pointers}) == 1)
    size = "d" if suffix == "l" else suffix
    if load:
        mov = x86(site, canonical)
        case = Case(mov.arch, mov.asm, f"⟨.load, .{size}⟩", mov.post, kind="faultMove")
        platform, access = "faultMove", "load"
    else:
        require(all(args[i].startswith(width + " ") for i in values))
        accumulator = f"%{'e' if suffix == 'l' else 'r'}cx, (%rsi)"
        asm = f"{'' if kind == 'xchg' else 'lock '}{kind}{suffix} {accumulator}"
        case = Case("x86_64", asm, f"⟨.{kind}, .{size}⟩", kind="faultUpdate")
        platform, access = "faultUpdate", "update"
    edge = dict(platform=platform, access=access, width_bytes=SIZES[suffix] // 8,
                fallthrough=True, section=section, tag=tag, permissions="external",
                recovery="external", register_binding="external",
                compiler_barrier="memory" in clobbers)
    if error is not None:
        edge["error_operand"] = error
    if not load:
        edge.update(operation=kind, atomicity="external")
    return [([case], edge)]


def project(site, reason):
    """Return complete instruction paths and outstanding control obligations."""
    if (site["triple"].partition("-")[0] != "x86_64"
            or set(site["flags"]) - {"sideeffect", "alignstack"}):
        return None
    text = asm_text(site).strip(" \t\r\n")
    if text != text.strip():
        # A non-ASCII whitespace byte survived the ASCII trim. The reason
        # was computed from a stripped spelling, so the projection must
        # stay residual rather than re-derive a path from the trimmed text.
        return None
    code = uncomment(text)
    if not (site["callbr"] or site.get("successors")) and any(
            split_op(op)[0] in ("rdtsc", "rdtscp", "rdpmc")
            for op in code.replace(":", ";").replace("\n", ";").split(";")):
        return counter_paths(site, text)
    if not (site["callbr"] or site.get("successors")) and (special := privilege_case(site, text)):
        edge = dict(platform=special.kind, exception_delivery="external",
                    compiler_barrier="memory" in site["clobbers"])
        if special.kind == "syscall":
            edge.update(requires="EFER.SCE", register_binding="external", handler="external",
                        return_path="external", continuation=site["index"] + 1,
                        number_operand=syscall_number(site))
        if special.kind in ("invlpgb", "tlbsync"):
            edge.update(privilege="ring0", feature="INVLPGB", access="external")
            if special.kind == "invlpgb":
                edge.update(register_binding="external", translation_selection="external",
                            completion="asynchronous")
            else:
                edge.update(completion="issuer", access_drain="external")
        if special.kind in ("hlt", "stiHlt"):
            edge["wake"] = "external"
        if special.kind in ("rdpkru", "wrpkru"):
            edge.update(requires="CR4.PKE", register_binding="external")
        if special.kind == "msrStatus":
            edge.update(access="external", fault="GP(0)", exception_fixup="external",
                        status="zero_on_success")
        if special.kind in ("readDR", "writeDR"):
            edge.update(privilege="ring0", general_detect="clear", status_flags="undefined")
            if special.kind == "writeDR" and special.asm.endswith(("%dr6", "%dr7")):
                edge["write_readback"] = "external"
        if special.kind == "descriptor":
            edge.update(platform=special.asm[:4], operand_bytes=10, access="external",
                        memory_view="virtual", address_binding="external")
        if special.kind == "cpuid":
            edge.update(response="external", order="hwFence",
                        subleaf="operand" if len(site["operands"]) == 2 else "incoming_ecx")
        if special.kind == "portIO":
            edge["device_spec"] = "external"
        if special.kind == "platformRegister":
            edge.update(operation=special.op[1:], feature="external",
                        register_binding="external")
            if special.op.startswith(".readSegment") or special.op in (
                    ".rdrand", ".rdseed", ".xgetbv", ".str"):
                edge["response"] = "external"
            if special.op == ".serialize":
                edge["order"] = "hwFence"
        return [([special], edge)]
    if not (site["callbr"] or site.get("successors")) and (record := templates.local_fixup(text)):
        if paths := fault_access(site, record):
            return paths
    if site["callbr"] or site.get("successors"):
        if record := templates.relative_fixup(text):
            return fault_move(site, record)
        paths = templates.branch_paths(site, text)
        return [([transfer(op) for op in ops], dict(local_target=targets[0])
                 if isinstance(targets[0], int) else dict(successors=targets))
                for ops, targets in paths]
    if paths := symbolic_lea(site, text):
        return paths
    if pair := compare_case(site, text) or arithmetic_case(site, text) or literal_case(site, text):
        return [([pair], dict(fallthrough=True, compiler_barrier="memory" in site["clobbers"],
                              register_binding="external"))]
    mnemonic, args = split_op(text)
    if text[:-1] == "movs" and text[-1] in SIZES:
        return string_move(site, text[-1])
    if mnemonic == "rep" and args[:-1] == "stos" and args[-1] in SIZES:
        return repeat_store(site, args[-1])
    if {"stac", "clac"}.intersection(words(code)):
        return access_paths(site, text)
    if mnemonic[:-1] in ("mul", "imul", "div", "idiv") and mnemonic[-1] in "lq" and args == "$2":
        return wide_arithmetic(site, (mnemonic[:-1], mnemonic[-1]))
    if text in ("mfence", "sfence", "lfence", "pause"):
        return [([Case("x86_64", text, f".hintop .{text}", kind="hint")], dict(fallthrough=True))]
    if reason == "implicit-width" and mnemonic.isascii() and mnemonic.isalpha() and args and "\n" not in args:
        tokens = [placeholder(t.strip()) for t in args.split(",")]
        if all(t and t[1] in ("b", "w", "k", "q") for t in tokens):
            view, = {t[1] for t in tokens}
            op = mnemonic + ("l" if view == "k" else view)
            return [([x86(site, op + " " + args)], dict(fallthrough=True))]
    if text == "ud2":
        return [([Case("x86_64", text, ".ud2", kind="trap")], dict(trap="UD"))]
    if not text:
        cs = [c for c in site["constraints"].split(",") if c and not c.startswith("~")]
        ty = templates.inputs(site)[len(cs) - 1].split()[0]
        require(ty in ("i8", "i16", "i32", "i64", "ptr"))
        tied = cs == ["=r", "0"] and site["signature"] == ty and site["result"] is not None
        require(tied or (cs == ["r"] and site["signature"] == "void" and site["result"] is None))
        case = Case("x86_64", "", kind="emptyRegister")
        return [([case], dict(input=0, tied_output=tied, type=ty))]
    if reason in ("rdmsr", "wrmsr", "control-register", "cli", "sti"):
        section, = templates.split_sections(text)
        op, = templates.operations(section)
        case = system_case(site, op)
        return [([case], dict(platform=op, exception_delivery="external"))]
    if reason == "cmpxchg16b" and text.split() == ["lock", "cmpxchg16b", "$1"]:
        cs = [c for c in site["constraints"].split(",") if not c.startswith("~")]
        require(cs == ["={@ccz}", "=*m", "={ax}", "={dx}", "{bx}", "{cx}", "*m", "2", "3"])
        args = templates.inputs(site)
        require(args[1] == args[6] and args[1].startswith("ptr elementtype(i128) "))
        require(all(args[i].startswith("i64 ") for i in (4, 5, 7, 8)))
        case = Case("x86_64", "lock cmpxchg16b (%rsi)", "compareExchange", kind="compareExchange")
        return [([case], dict(platform="CX16", exception_delivery="external"))]
    if reason == "implicit-width" and ".pushsection" in text:
        section, = templates.split_sections(text)
        op, = templates.operations(section)
        if binary(op) == ("mov", "$1", "$0"):
            require(site["signature"] in ("i64", "ptr"))
            return [([alternative(site, "movq $1,$0")], dict(fallthrough=True))]
    if reason == "call":
        target = templates.direct_call(site, text)
        require(target)
        return [([transfer("callq")], dict(callee=target, continuation=site["index"] + 1))]
    if reason == "alternatives":
        paths = []
        for section in templates.split_sections(text):
            ops = templates.operations(section)
            if not ops:
                paths.append(([], dict(fallthrough=True)))
                continue
            op, = ops
            if split_op(op)[0] == "div" and split_op(op)[1]:
                paths.append(([divider_clear(site, op)],
                              dict(fallthrough=True, fault="DE", exception_delivery="external",
                                   register_binding="external")))
            elif target := templates.direct_call(site, op):
                paths.append(([transfer("callq")], dict(callee=target, continuation=site["index"] + 1)))
            else:
                paths.append(([alternative(site, op)], dict(fallthrough=True)))
        require(any(ops for ops, _ in paths))
        return paths


def encode(case, mc):
    """Round-trip each instruction separately. Reject fixups and extra rows."""
    if case.kind in ("compare", "literal"):
        parts = [encode(Case(case.arch, op), mc) for op in case.asm.splitlines()]
        require(tuple(map(len, parts)) == case.lengths, "unexpected instruction boundaries")
        return b"".join(parts)
    if case.kind == "arithmetic":
        return b"".join(encode(Case(case.arch, op), mc) for op in case.asm.splitlines())
    if case.kind in ("saveFlags", "stiHlt", "counter", "msrStatus"):
        if case.kind == "counter":
            require(case.op in ("rdtsc", "rdtscp", "rdpmc"))
            require(case.asm == case.op or case.asm == "lfence\nrdtsc" and case.op == "rdtsc")
        elif case.kind == "msrStatus":
            require(case.asm in ("rdmsr\nxorl %esi, %esi", "wrmsr\nxorl %eax, %eax"))
        else:
            require(case.asm == ("sti\nhlt" if case.kind == "stiHlt" else "pushfq\npopq %rcx"))
        return b"".join(encode(Case(case.arch, op), mc) for op in case.asm.splitlines())
    features = []
    if case.asm == "serialize":
        features.append("-mattr=+serialize")
    if case.reason == "lse":
        features.append("-mattr=+lse")
    if case.kind == "emptyRegister":
        return b""
    if case.kind in ("directCall", "jump", "conditional"):
        # Let LLVM resolve a forward label and check the displacement and padding.
        op = case.asm.split()[0]
        source = f"{op} 1f\n.fill 16,1,144\n1:\n"
        blob = decoder.assemble(source, mc, case.arch)
        expected = {"callq": "e810000000", "jmp": "eb10", "jne": "7510", "je": "7410"}[op]
        if blob != bytes.fromhex(expected) + b"\x90" * 16:
            raise ValueError(f"bad relative encoding for {case.asm}")
        data = blob[:-16]
    else:
        data = decoder.assemble(case.asm, mc, case.arch, features)
    if case.arch == "aarch64":
        if len(data) != 4:
            raise ValueError(f"bad AArch64 word for {case.asm}")
    else:
        decoder.check_encoding(case.asm, data)
    return data


PRELUDE = """import Solver.Binary.Decode
import Klean.Isa
import Klean.AxiomGate
import Solver.Certificate.RipLea
import Solver.Certificate.TestByte
import Solver.Certificate.LockCmpxchg
import Solver.Isa.LockedAtomic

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


def transfer_certificate(case, data, name, encoded):
    if case.kind == "emptyRegister":
        return f"""
theorem {name}Effect (s : Cpu) (r : GPR) (width : Size) (v : Val) (h : s.getReg width r = v) :
    X86.run [] s = s ∧ (X86.run [] s).getReg width r = v :=
  Klean.Isa.Transfer.emptyRegister s r width v h
theorem {name} : (X86.run [] (initial 0)).getReg .q .rcx = 3 := by decide +kernel
"""
    if case.kind == "compareExchange":
        require(data == bytes.fromhex("f0480fc70e"), "unexpected CX16 encoding")
        return f"""
open Klean.Isa.System in
theorem {name}Effect (s : Cpu) (access : Bool) :
    (compareExchange s access).isSome = (access && aligned16 (s.getReg .q .rsi)) := by
  have h := compareExchange_sound s access
  cases e : compareExchange s access <;> simp only [e] at h
  · exact h.symm
  · exact h.1.symm
open Klean.Isa.System in
theorem {name} : (match compareExchange ((initial 0).setReg .q .rdx 0) true,
      compareExchange (initial 0) true with
    | some t, some u => t.flags.zf && !u.flags.zf && t.rip == 5 &&
        t.readMem .q 0 == 5 && t.readMem .q 8 == 3 && u.getReg .q .rdx == 0
    | _, _ => false) = true := by decide +kernel
"""
    if case.kind == "system":
        test = {".cli": "!t.enabled && !t.shadow", ".sti": "t.enabled && t.shadow",
                ".rdmsr": "t.cpu.getReg .q .rax == 7 && t.cpu.getReg .q .rdx == 1",
                ".wrmsr": "_req == some (.write (.msr 3) 17179869270)"}.get(case.op)
        if test is None:
            cr = case.op.split()[1]
            test = ("t.cpu.getReg .q .rcx == 4294967303" if case.op.startswith(".read")
                    else f"_req == some (.write (.control {cr}) 3)")
        return f"""
open Klean.Isa.System in
theorem {name}Effect (p : Platform) (s : State) :
    execute p s [{encoded}] = some (request s ({case.op}), retire p s ({case.op}) {len(data)}) :=
  decoded p s (by decide +kernel)
open Klean.Isa.System in
theorem {name} : (match execute ⟨fun _ => some 4294967303, fun _ _ => true⟩
      ⟨initial 0, {str(case.op == ".cli").lower()}, false⟩ [{encoded}] with
    | some (_req, some t) => t.cpu.rip == {len(data)} && ({test})
    | _ => false) = true := by decide +kernel
"""
    target = len(data) + (0 if case.asm.startswith("je ") else 16)
    post = f"t.stopped = false ∧ t.rip = {target}"
    if case.kind == "trap":
        post = "t.stopped = true ∧ t.rip = 0"
    if case.post:
        post += " ∧ " + case.post
    law = {
        "trap": 's.halt (.byDesign "ud2: #UD is the instruction\'s meaning")',
        "jump": f"s.setRipChecked (s.rip + {len(data)} + 16)",
        "conditional": f"if Cc.eval .{case.asm[1:3].strip()} s.flags then s.setRipChecked (s.rip + {len(data)} + 16) else s.setRip (s.rip + {len(data)})",
        "directCall": """if canonical (s.rip + 5 + 16) then
      { s with
        rip := s.rip + 5 + 16
        regs := s.regs.set .rsp (s.regs.get .rsp - 8)
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8) (s.rip + 5) }
    else s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)")""",
    }[case.kind]
    args = {"jump": "16 2", "conditional": f".{case.asm[1:3].strip()} 16 2",
            "directCall": "16", "trap": ""}[case.kind]
    return f"""
def {name}Instr : Instr := ⟨{case.op}, {len(data)}⟩
theorem {name}Effect (s : Cpu) (live : s.ms = none) :
    X86.step {name}Instr s = {law} :=
  Klean.Isa.Transfer.{case.kind} s {args} live
theorem {name} : let t := X86.step {name}Instr (initial 0)
    {post} := by decide +kernel
"""


# Namespace and operation type for effects parameterized by a canonical
# encoding. The kernel checks the bytes before instantiating each theorem.
ENCODED_EFFECTS = {
    "syscall": ("Solver.Isa.Syscall", "Direction"),
    **{op: ("Solver.Isa.Broadcast", "Solver.Machine.Arch.X86.Broadcast.Code")
       for op in ("invlpgb", "tlbsync")},
    "counter": ("Solver.Isa.Counter", "Code"),
    "msrStatus": ("Solver.Isa.MsrStatus", "Direction"),
    "readDR": ("Solver.Isa.Debug", "Solver.Machine.Arch.X86.Debug.Move"),
    "writeDR": ("Solver.Isa.Debug", "Solver.Machine.Arch.X86.Debug.Move"),
    "faultMove": ("Solver.Isa.FaultMove", "Move"),
    "faultUpdate": ("Solver.Isa.FaultUpdate", "Update"),
    "platformRegister": ("Solver.Isa.PlatformRegister",
                         "Solver.Machine.Arch.X86.PlatformRegister.Op"),
    "rdpkru": ("Solver.Isa.ProtectionKey", "Solver.Machine.Arch.X86.ProtectionKey.Instruction"),
    "wrpkru": ("Solver.Isa.ProtectionKey", "Solver.Machine.Arch.X86.ProtectionKey.Instruction"),
}


def privilege_certificate(case, data, name):
    encoded = ", ".join(f"0x{b:02x}" for b in data)
    if case.kind in ("hlt", "stiHlt"):
        enable = case.kind == "stiHlt"
        require(data == bytes.fromhex("fbf4" if enable else "f4"), "unexpected halt sequence")
        flag = str(enable).lower()
        return f"""
theorem {name} : ([{encoded}] : List (BitVec 8)) =
    (if {flag} then [0xfb, 0xf4] else [0xf4]) := by decide +kernel
theorem {name}Effect : Solver.Isa.HaltEffect {flag} [{encoded}] :=
  Solver.Isa.halt_effect _ {name}
"""
    if case.kind in ENCODED_EFFECTS:
        namespace, ty = ENCODED_EFFECTS[case.kind]
        op = case.op
        if case.kind == "counter":
            fenced = str(case.asm.startswith("lfence\n")).lower()
            op = f"⟨.{op}, {fenced}⟩"
        if case.kind in ("rdpkru", "wrpkru"):
            encoding = f"Solver.Machine.Arch.X86.ProtectionKey.decode [{encoded}] = some {name}Op"
        else:
            encoding = f"{name}Op.bytes = [{encoded}]"
        return f"""
open {namespace} in
def {name}Op : {ty} := {op}
theorem {name} : {encoding} := by decide +kernel
theorem {name}Effect : {namespace}.Effect {name}Op [{encoded}] :=
  {namespace}.effect _ {name}
"""
    if case.kind == "accessFlag":
        value = {"stac": "true", "clac": "false"}[case.asm]
        before = 512 if value == "true" else 512 | (1 << 18)
        return f"""
open Solver.Isa in
theorem {name}Effect : AccessEffect {value} [{encoded}] :=
  access_effect _ (by decide +kernel)
open Solver.Machine.Arch.X86 in
theorem {name} :
    let a : State := ⟨initial 0, .kernel, fun _ => 0, fun _ => 0, {before}, true, []⟩
    let b := setAC a {value}
    (flags b)[18] = {value} ∧ b.isa.rip = 3 ∧ deliverable b = true := by decide +kernel
"""
    if case.kind == "descriptor":
        table = case.asm[1:4]
        check = (f"b.tables .{table} = ⟨0x1234, 0xffff800000001234⟩" if case.asm.startswith("l")
                 else f"read b.core.isa.mem 0 = a.tables .{table}")
        return f"""
open Solver.Isa.Descriptor in
theorem {name}Effect : Effect {case.op} [{encoded}] :=
  effect _ (by decide +kernel)
open Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.Descriptor in
theorem {name} :
    let cpu := ((initial 0).writeMem .w 0 0x1234).writeMem .q 2 0xffff800000001234
    let a : File := ⟨⟨cpu, .kernel, fun _ => 0, fun _ => 0, 512, true, []⟩,
      fun k => if k = .idt then ⟨0xfff, 0x123456789⟩ else ⟨0x17, 0x2000⟩⟩
    let b := ({case.op} : Transfer).finish a
    {check} ∧ b.core.isa.rip = 3 ∧ b.core.shadow = false ∧ irqEnabled b.core = true :=
  by decide +kernel
"""
    if case.kind == "cpuid":
        return f"""
open Solver.Isa.Serialization in
theorem {name}Effect : CpuidEffect [{encoded}] :=
  cpuid_effect (by decide +kernel)
open Solver.Machine.Arch.X86 Solver.Machine.Arch.X86.Cpuid in
theorem {name} :
    let cpu := ((initial 0).setReg .q .rax 0x100000001).setReg .q .rcx 0x200000003
    let a : State := ⟨cpu, .kernel, fun _ => 0, fun _ => 0, 512, true, []⟩
    let r : Reply := ⟨0xffffffff, 2, 3, 4⟩
    let b := finish a r
    request a = (1, 3) ∧
    b.isa.regs.get .rax = 0xffffffff ∧ b.isa.regs.get .rbx = 2 ∧
    b.isa.regs.get .rcx = 3 ∧ b.isa.regs.get .rdx = 4 ∧
    b.isa.rip = 2 ∧ b.shadow = false ∧ irqEnabled b = true := by decide +kernel
"""
    if case.kind == "portIO":
        mnemonic, operands = case.asm.split(" ", 1)
        width = SIZES[mnemonic[-1]] // 8
        port = 4 if "%dx" in operands else int(operands.partition("$")[2].partition(",")[0])
        event, value = ("portIn", 42) if mnemonic.startswith("in") else ("portOut", 86)
        return f"""
open Solver.Isa in
theorem {name}Effect : PortEffect {case.op} [{encoded}] :=
  port_effect _ (by decide +kernel)
open Solver.Machine.Arch.X86 in
theorem {name} :
    let op : PortIO.Instruction := {case.op}
    let a : State := ⟨initial 0, .kernel, fun _ => 0, fun _ => 0, 512, true, []⟩
    let b := op.finish a 42
    op.event 0 a 42 = .{event} 0 {port} {width} {value} ∧
    b.isa.rip = {len(data)} ∧ b.isa.regs.get .rax = {value} ∧
    b.shadow = false ∧ irqEnabled b = true := by decide +kernel
"""
    if case.kind == "swapgs":
        require(data == bytes.fromhex("0f01f8"), "unexpected SWAPGS encoding")
        return f"""
open Solver.Core Solver.Machine.Arch.X86 Solver.Isa in
theorem {name}Effect {{p : Platform}} (cfg : Config) (site : EnvSpec.Asm.Site) (i : CpuId)
    (s : MachineState (platform p)) (k : ((s.cpus i).arch : State).mode = .kernel)
    (live : ((s.cpus i).arch : State).isa.stopped = false) :
    let R : CpuRule (platform p) := rule cfg (fun j c o =>
      j = i ∧ (c.arch : State).isa.stopped = false ∧ o = .swapgs)
    ∃ t, Steps (marked (CpuRule.machine R) site i) s (siteTrace site i .tau) t ∧
      ((t.cpus i).arch : State).read .gsBase = ((s.cpus i).arch : State).read .kernelGsBase ∧
      ((t.cpus i).arch : State).read .kernelGsBase = ((s.cpus i).arch : State).read .gsBase := by
  obtain ⟨t, path, gs, kernel, _⟩ := swapgs_steps cfg site i s k live
  exact ⟨t, path, gs, kernel⟩
open Solver.Machine.Arch.X86 in
theorem {name} :
    let a : State := ⟨initial 0, .kernel, fun _ => 0, fun _ => 7, 512, false, []⟩
    (swapgs a).isa.gsBase = 7 ∧ (swapgs a).read .kernelGsBase = 4096 := by decide +kernel
"""
    if case.kind == "saveFlags":
        require(data == bytes.fromhex("9c59"), "unexpected flags encoding")
        return f"""
open Solver.Machine.Arch.X86 in
theorem {name}Effect (a : State) (h : a.isa.stopped = false) :
    let t := X86.step ⟨.pop .q (.reg .rcx), 1⟩ (pushfq a).isa
    t.regs.get .rcx = savedFlags a ∧ t.regs.get .rsp = a.isa.regs.get .rsp ∧
    t.mem = (pushfq a).isa.mem ∧ t.stopped = false :=
  saveFlags a .rcx 1 h (by decide)
open Solver.Machine.Arch.X86 in
theorem {name} :
    let a : State := ⟨initial 0, .kernel, fun _ => 0, fun _ => 0, 512, false, []⟩
    let t := X86.step ⟨.pop .q (.reg .rcx), 1⟩ (pushfq a).isa
    t.rip = 2 ∧ t.regs.get .rcx = 514 ∧ t.regs.get .rsp = 512 := by decide +kernel
"""
    require(case.kind == "invlpg" and data == bytes.fromhex("0f013e"),
            "unexpected invalidation encoding")
    return f"""
open Solver.Core Solver.Machine.Arch.X86 in
theorem {name}Effect {{p : Platform}} (cfg : Config) (i : CpuId) (s : MachineState (platform p))
    (h : ((s.cpus i).arch : State).mode = .kernel)
    (site : EnvSpec.Asm.Site) (memory : "memory" ∈ site.clobbers) :
    let va := ((s.cpus i).arch : State).isa.regs.get .rsi |>.toNat.toUInt64
    let R : CpuRule (platform p) := rule cfg (fun j _ o => j = i ∧ o = .invlpg va 3)
    ∃ t, Steps (CpuRule.machine (Solver.Isa.withClobber R site)) s
      [.vis (.tlbInvalidate i (some va)), Solver.Isa.marker site i] t ∧
      (t.cpus i).tlb va = none ∧ ∀ j, j ≠ i → (t.cpus j).tlb = (s.cpus j).tlb :=
  by
    intro va R
    obtain ⟨t, ht, localFlush, other⟩ := Solver.Isa.invalidate_step cfg i s va 3 h
    exact ⟨t, Solver.Isa.clobber_steps site i memory ht, localFlush, other⟩
open Solver.Machine.Arch.X86 in
theorem {name} :
    let cfg : Config := ⟨id, fun _ => 0, fun _ => 0, fun _ _ t => t⟩
    let cache := invlpg cfg 0 (fun _ => some 1)
    cache 0 = none ∧ cache 1 = some 1 := by decide +kernel
"""


MACHINE_LEMMAS = {"descriptor": "Solver.Isa.Descriptor.effect",
                  "hlt": "Solver.Isa.halt_effect", "stiHlt": "Solver.Isa.halt_effect",
                  **{kind: ns + ".effect" for kind, (ns, _) in ENCODED_EFFECTS.items()},
                  "accessFlag": "Solver.Isa.access_effect",
                  "cpuid": "Solver.Isa.Serialization.cpuid_effect",
                  "saveFlags": "Solver.Isa.saveFlags_steps", "invlpg": "Solver.Isa.invalidate_step",
                  "swapgs": "Solver.Isa.swapgs_steps", "portIO": "Solver.Isa.port_effect"}


def certificate(case, data, name):
    if case.kind == "symbolicLea":
        require(len(data) == 7 and data[3:] == bytes(4), "expected an empty disp32 field")
        header = ", ".join(f"0x{b:02x}" for b in data[:3])
        return f"""
open Solver.Certificate.RipLea in
theorem {name} : Encodes [{header}] .rcx := by
  intro a b c d
  rfl
open Solver.Certificate.RipLea in
theorem {name}Effect (a b c d : UInt8) (pc symbol : Val)
    (resolved : disp32 a b c d = symbol - (pc + 7)) :
    Verified [{header}, a, b, c, d] .rcx pc symbol :=
  relocated {name} a b c d pc symbol resolved
"""
    if case.kind == "arithmetic":
        encoded = ", ".join(f"0x{b:02x}" for b in data)
        return f"""
open Solver.Isa.Jit.X64
def {name}Ops : List Arithmetic := {case.op}
theorem {name}Effect :
    Arithmetic.bytes {name}Ops = [{encoded}] ∧
    Klean.Isa.IsaDischarge.x86 ({name}Ops.map fun a => instr a.code) (Arithmetic.run {name}Ops) :=
  Arithmetic.sequence _ _ (by decide +kernel)
theorem {name} :
    let t := X86.run ({name}Ops.map fun a => instr a.code) (initial 0)
    t.stopped = false ∧ t.rip = {len(data)} := by decide +kernel
"""
    if case.kind == "compare":
        return f"""
def {name}Code : Solver.Isa.Compare.Code := {case.op}
theorem {name}Effect : {name}Code.Effect :=
  {name}Code.effect (by decide +kernel)
theorem {name} :
    let t := X86.run [{name}Code.first, {name}Code.last] (initial 0)
    t.stopped = false ∧ t.rip = {len(data)} ∧ {case.post} := by decide +kernel
"""
    if case.kind in MACHINE_LEMMAS:
        return privilege_certificate(case, data, name)
    if case.arch == "x86_64":
        encoded = ", ".join(f"0x{b:02x}" for b in data)
        if case.kind == "literal":
            return f"""
open Solver.Isa.Jit.Expansion.X64 in
theorem {name} : [{encoded}] = encoding {case.op} := by decide +kernel
open Solver.Isa.Jit.Expansion.X64 in
theorem {name}Effect : Effect {case.op} [{encoded}] := effect _ _ _ _ {name}
"""
        if case.kind == "wide":
            return f"""
def {name}Code : Solver.Isa.Wide.Code := {case.op}
theorem {name} : Solver.Isa.Wide.Code.decode [{encoded}] = some {name}Code :=
  by decide +kernel
theorem {name}Effect : {name}Code.Effect [{encoded}] :=
  {name}Code.effect {name}
"""
        if case.kind == "repeatStore":
            size = case.op.split()[-1]
            width = SIZES[case.asm.split()[1][-1]] // 8
            return f"""
open Solver.Isa.RepeatStore in
theorem {name}Effect : Effect {size} [{encoded}] :=
  effect _ (by decide +kernel)
open Solver.Isa.RepeatStore in
theorem {name} :
    let c := initial 0
    let u := X86.run (List.replicate 3 (instr {size})) c
    let t := X86.step (instr {size}) u
    u.rip = 0 ∧ u.regs.get .rcx = 0 ∧ u.regs.get .rdi = {6 + 3 * width} ∧
    t.rip = {len(data)} ∧ t.stopped = false ∧ t.readMem {size} 6 = 86 ∧
    t.readMem {size} {6 + width} = 86 ∧ t.readMem {size} {6 + 2 * width} = 86 :=
  by decide +kernel
"""
        if case.kind and case.kind != "hint":
            return transfer_certificate(case, data, name, encoded)
        if case.asm == "mfence":
            require(case.op == ".hintop .mfence" and data == bytes.fromhex("0faef0"))
            return f"""
def {name}Instr : Instr := ⟨{case.op}, {len(data)}⟩
theorem {name}Effect : Klean.Isa.IsaDischarge.x86 [{name}Instr] (fun s => s.advance 3) :=
  Solver.Isa.Serialization.mfence_checked
theorem {name} : let t := X86.step {name}Instr (initial 0)
    t.stopped = false ∧ t.rip = 3 := by decide +kernel
"""
        length = f"({name}Bytes.length)"
        decoded = (f"Solver.Binary.decode {name}Bytes = some (.user {name}Instr) ∧ "
                   if case.exact_decode else "")
        law = case.law or "dataOf (X86.step INSTR u) = dataOf (u.setRip nr) := rfl"
        return f"""
def {name}Bytes : List UInt8 := [{encoded}]
def {name}Instr : Instr := ⟨{case.op}, {length}⟩
theorem {name}Effect (s : Cpu) :
    let u := {{s with ms := none}}
    let nr := u.rip + {len(data)}
    {law.replace("INSTR", name + "Instr")}
theorem {name} : {decoded}let t := X86.step {name}Instr (initial {case.address or 0})
    t.stopped = false ∧ t.rip = {len(data)}{(' ∧ ' + case.post) if case.post else ''} :=
  by decide +kernel
"""
    word = int.from_bytes(data, "little")
    start = f"{{ ArmState.default with program := [(0, {name}Raw)] }}"
    regs = [token[1:] for token in words(case.asm) if arm_number(token)]
    for i in sorted(set(regs[1:])):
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


def locked_atomic(case):
    """One-cell locked instructions. CMPXCHG16B uses the system interface."""
    return (case.arch == "x86_64" and case.asm.startswith("lock ")
            and not case.kind and not case.reason)


def system_transfer(case):
    # The machine has CR0/2/3/4. CR8 remains a local interface check.
    return case.kind == "system" and not case.op.endswith(" .cr8")


def machine_certificate(case, data, name, theorem):
    """Reuse the local equation, including data-dependent results, at every selected key."""
    if case.cmpxchg_size:
        args = f".{case.cmpxchg_size} .rsi .rdi {name}Bytes.length"
        return f"""
open Solver.Certificate.LockCmpxchg in
theorem {theorem} (selectKey : EnvSpec.Asm.Key → Bool) :
    {name}Instr = instr {args} ∧ Receipt {args} selectKey :=
  ⟨rfl, replay _ _ _ _ selectKey⟩
"""
    if case.test_byte:
        mask, cc = case.test_byte
        return f"""
open Solver.Certificate.TestByte in
theorem {theorem} (selectKey : EnvSpec.Asm.Key → Bool) :
    Receipt {name}Bytes .rsi 0 {mask} {str(cc == "nz").lower()} selectKey :=
  replay {name}.1 _ selectKey
"""
    if case.arch == "aarch64":
        return f"""
open Solver.Isa.Dispatch.Occurrence in
theorem {theorem} (p : Solver.Core.Platform) (selectKey : EnvSpec.Asm.Key → Bool) :
    Verified selectKey (fetched (p := p) {name}Raw) progress :=
  armReplay _ {name}Effect selectKey
"""
    law = case.law or "dataOf (X86.step INSTR u) = dataOf (u.setRip nr) := rfl"
    bindings, eq, result = law.partition("dataOf (X86.step INSTR u) = ")
    rhs, proof, _ = result.partition(" := ")
    if not eq or not proof:
        raise ValueError("unrecognized sequential instruction equation")
    return f"""
open Solver.EndToEnd.Instruction in
def {name}Entry : Entry where
  op := {name}Instr
  effect u :=
    let nr := u.rip + {len(data)}
    {bindings}{rhs}
open Solver.EndToEnd.Instruction in
theorem {theorem} (selectKey : EnvSpec.Asm.Key → Bool) :
    Verified (occurrences selectKey {name}Entry) :=
  replay (e := {name}Entry) {name}Effect selectKey
"""


def barrier_shape(site):
    """Only location and target are irrelevant to the checked barrier predicate."""
    if lower(site) != BARRIER:
        raise ValueError("invalid compiler barrier")
    return site["text"], tuple(site["flags"]), site["constraints"], tuple(site["clobbers"])


def barrier_certificate(shape, name):
    text, flags, constraints, clobbers = (json.dumps(x, ensure_ascii=False) for x in shape)
    return f"""
def {name}Site (block : String) (index : Nat) (triple : String) : EnvSpec.Asm.Site :=
  ⟨block, index, none, false, [], triple, .emptyMemoryClobber,
    {text}, {flags}, {constraints}, {clobbers}, "void", []⟩
open Solver.Isa.Dispatch.Occurrence in
theorem {name} (source function block : String) (index : Nat) (triple : String)
    (p : Solver.Core.Platform) (hardware : Solver.Core.MachineSemantics p) :
    BarrierCertificate ⟨source, function, {name}Site block index triple⟩ hardware :=
  barrierReplay _ rfl hardware
"""


def syscall_shape(site):
    """The ordered constraints and operand types used by the entry proof."""
    output, *fields = site["constraints"].split(",")
    return output, tuple((fields[i], v.split()[0]) for i, v in enumerate(site["operands"]))


def syscall_layout(shape):
    output, inputs = shape
    args = ", ".join(f"({json.dumps(c)}, {json.dumps(t)})" for c, t in inputs)
    return f"⟨{json.dumps(output)}, [{args}]⟩"


def syscall_certificate(shape, slot, instruction, name):
    return f"""
open Solver.Isa.Syscall in
theorem {name} : Numbered {syscall_layout(shape)} {slot} Direction.enter.bytes :=
  numbered {instruction}Effect (by decide +kernel)
"""


def check_shard(entries, path, direct=(), barriers=(), syscalls=()):
    names = [name for name, _, _ in entries]
    names += [name + "Effect" for name, _, _ in entries]
    source = "import Solver.Isa.Instruction\n" + PRELUDE
    for shape, name in barriers:
        names.append(name)
        source += barrier_certificate(shape, name)
    for name, case, data in entries:
        source += certificate(case, data, name)
        if locked_atomic(case):
            names.append(name + "Atomic")
            source += f"""
theorem {name}Atomic : Solver.Isa.LockedAtomic.Receipt {name}Instr :=
  Solver.Isa.LockedAtomic.receipt _ (by decide +kernel)
"""
        if case.kind == "syscall":
            for (shape, slot), proof in syscalls:
                names.append(proof)
                source += syscall_certificate(shape, slot, name, proof)
        if name in direct:
            names.append(name + "Machine")
            source += machine_certificate(case, data, name, name + "Machine")
        if system_transfer(case):
            names.append(name + "Machine")
            encoded = ", ".join(f"0x{b:02x}" for b in data)
            source += f"""
open Solver.Isa in
theorem {name}Machine : SystemTransfer.Effect ({case.op}) [{encoded}] :=
  SystemTransfer.effect _ (by decide +kernel) rfl
"""
    source += """
open Lean in
run_cmd do
  let env ← getEnv
  for n in [""" + ", ".join("``" + name for name in names) + """] do
    unless Klean.constantOk env n do throwError "unexpected axioms in {n}"
"""
    path.write_text(source)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", str(path.resolve())],
                   cwd=ROOT, check=True)


def flat_site(record):
    """Canonical flat site record from the flat or nested Asm.Key layout."""
    site = record.get("site", record)
    return dict(site, source=record["source"], function=record["function"])


def site_digest(record):
    """Digest of the complete canonical flat site, including operands and
    constraints, in sorted-key compact JSON. This is provenance only; semantic
    admission uses the structured fields."""
    key = json.dumps(flat_site(record), sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(key).hexdigest()


def discharge(sites, work, mc, mapping=None):
    counts, prefix = Counter(), Counter()
    reasons, cases, uses = Counter(), {}, Counter()
    direct, barriers, barrier_uses = Counter(), {}, Counter()
    syscalls = {}
    targets, x86_groups = Counter(), Counter()
    functions, residual = set(), set()
    callees, hardware, debt = Counter(), Counter(), Counter()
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
        paths = None
        if isinstance(case, str) and case != BARRIER:
            try:
                paths = project(site, case)
            except (ValueError, IndexError, KeyError):
                # Missing constants, unsupported directives and partial
                # translations must retain the original residual reason.
                paths = None
        cfg = []
        name = None
        if paths:
            names = set()
            for ops, edge in paths:
                ids = [cases.setdefault(op, f"insn{len(cases)}") for op in ops]
                names.update(ids)
                if edge.get("platform") == "syscall":
                    key = syscall_shape(site), edge["number_operand"]
                    edge["number_certificate"] = syscalls.setdefault(key, f"syscallInput{len(syscalls)}")
                cfg.append(dict(edge, instructions=ids))
                if "callee" in edge:
                    callees[edge["callee"]] += 1
            uses.update(names)
            if len(names) == 1:
                name, = names
            kinds = {op.kind for ops, _ in paths for op in ops}
            if kinds & MACHINE_LEMMAS.keys():
                category = "x86System"
                hardware[next(edge["platform"] for edge in cfg if "platform" in edge)] += 1
            elif kinds & {"system", "compareExchange"}:
                category = "x86System"
                hardware[case] += 1
            elif "emptyRegister" in kinds:
                category = "emptyRegister"
            else:
                category = "x86lean"
                groups = ("hint", "trap", "repeatStore", "compare", "arithmetic", "literal", "wide",
                          "symbolicLea")
                group = next((k for k in groups if k in kinds), case)
                x86_groups[group] += 1
        elif isinstance(case, Case):
            name = cases.setdefault(case, f"insn{len(cases)}")
            uses[name] += 1
            reason = case.reason
            category = TCB if reason else BACKEND[case.arch]
        else:
            category = BARRIER if case == BARRIER else TCB
            reason = case
        machine = None
        if category == BARRIER:
            machine = barriers.setdefault(barrier_shape(site), f"barrier{len(barriers)}")
            barrier_uses[machine] += 1
        elif isinstance(case, Case) and not case.reason and not case.kind:
            # A canonical instruction can occur on a CFG edge as well as alone.
            direct[name] += 1
            machine = name + "Machine"
        if category == TCB:
            residual.add(fn)
            debt[debt_kind(site, reason)] += 1
            reasons[reason] += 1
        counts[category] += 1
        # Older extractors swallowed the rest of a function at a multiline
        # callbr. Show the corresponding prefix without dropping any records.
        if not after_branch:
            prefix[category] += 1
        after_branch |= site["callbr"]
        if mapping:
            digest_value = site_digest(row)
            row = dict(source=fn[0], function=fn[1], block=site["block"], index=site["index"])
            row.update(site_sha256=digest_value, category=category, instruction=name)
            row["binary_binding"] = "MissingBinaryBinding"
            row["compiler_barrier"] = "memory" in site["clobbers"]
            if machine:
                row["machine_effect"] = machine
            if cfg:
                row["cfg"] = cfg
                if site["callbr"]:
                    row["llvm_successors"] = site["successors"]
            if category == TCB:
                row["reason"] = reason
                row["debt"] = debt_kind(site, reason)
            print(json.dumps(row), file=mapping)
    evidence, checks = {}, []
    for case, name in cases.items():
        data = encode(case, mc)
        if case.arch == "x86_64" and name in direct:
            family = decoder.classify(decoder.decode_one(data))
            x86_groups[family if family in ("lock", "gs") else "other"] += direct[name]
        record = {"sites": uses[name], "asm": case.asm, "arch": case.arch, "bytes": data.hex()}
        if case.arch == "aarch64":
            record["word"] = f"0x{int.from_bytes(data, 'little'):08x}"
        elif case.kind == "symbolicLea":
            record.update(interface="symbolicLea", relocation="signed disp32 at byte 3",
                          machine_lemma="Solver.Certificate.RipLea.Verified.step")
        elif case.kind == "arithmetic":
            record.update(interface=case.op, machine_lemma="Solver.Isa.Jit.X64.Arithmetic.block")
        elif case.kind == "literal":
            record.update(interface=case.op, lengths=case.lengths,
                          machine_lemma="Solver.Isa.Jit.Expansion.X64.effect")
        elif case.kind == "compare":
            record.update(interface=case.op, lengths=case.lengths,
                          machine_lemma="Solver.Isa.Compare.Code.effect")
        elif case.kind == "wide":
            record.update(interface=case.op, machine_lemma="Solver.Isa.Wide.Code.effect")
        elif case.kind in MACHINE_LEMMAS:
            record["interface"] = case.kind
            record["machine_lemma"] = MACHINE_LEMMAS[case.kind]
        elif case.kind in ("system", "compareExchange", "emptyRegister"):
            record["interface"] = case.op or case.kind
            if system_transfer(case):
                record["machine_lemma"] = "Solver.Isa.SystemTransfer.simulation"
                record["machine_effect"] = name + "Machine"
        else:
            record["instr"] = f"X86.Instr.mk ({case.op}) {len(data)}"
        if case.kind == "repeatStore":
            record["machine_lemma"] = "Solver.Isa.RepeatStore.simulation"
            record["fault_lemma"] = "Solver.Isa.RepeatStore.fault"
        if case.asm == "mfence":
            record["machine_lemma"] = "Solver.Isa.Serialization.mfenceSim"
        if name in direct:
            record.update(machine_effect=name + "Machine", direct_sites=direct[name],
                          machine_lemma=("Solver.EndToEnd.Instruction.replay" if case.arch == "x86_64"
                                         else "Solver.Isa.Dispatch.Occurrence.armReplay"))
        if case.reason:
            record["reason"] = case.reason
        else:
            if case.test_byte:
                record.update(condition=case.test_byte[1], machine_lemma="Solver.Certificate.TestByte.replay")
            if case.cmpxchg_size:
                record["machine_lemma"] = "Solver.Certificate.LockCmpxchg.replay"
            record["effect"] = name + "Effect"
            record["theorem"] = name
            if locked_atomic(case):
                record["atomic"] = name + "Atomic"
            checks.append((name, case, data))
        evidence[name] = record
    for i in range(0, len(checks), 32):
        check_shard(checks[i:i+32], work / f"Asm{i//32}.lean", direct, syscalls=syscalls.items())
    shapes = list(barriers.items())
    for i in range(0, len(shapes), 32):
        check_shard([], work / f"Barrier{i//32}.lean", barriers=shapes[i:i+32])

    def totals(c):
        return {"sites": sum(c.values()), **{k: c[k] for k in COUNTS}}

    return {"scope": "canonical sequential effects with external callee and platform obligations",
            "input_sha256": digest.hexdigest(),
            "counts": totals(counts), "through_first_callbr": totals(prefix),
            "functions": {"with_sites": len(functions), "with_residual": len(residual),
                          "all_sites_discharged": len(functions) - len(residual)},
            "targets": dict(targets), "x86_groups": dict(x86_groups),
            "coverage": {"property": "canonical sequential instruction effect",
                         "Extracted": sum(counts.values()),
                         "LocallyCertified": sum(counts.values()) - counts[TCB],
                         "ConditionallyMachineVerified": direct.total() + barrier_uses.total(),
                         "ClosedForProperty": 0},
            "machine": {"residual": ["binaryBinding"], "by_instruction": dict(direct),
                        "barriers": dict(barrier_uses),
                        "barrier_lemma": "Solver.Isa.Dispatch.Occurrence.barrierReplay",
                        "properties": {"x86lean": "registers, memory, PC, stop, shadow and marker",
                                       "LNSym": "fetched PC progress, error freedom and marker",
                                       BARRIER: "compiler marker with unchanged machine state"}},
            "residual_debt": dict(debt),
            "MissingBinaryBinding": sum(counts.values()),
            "callee_obligations": dict(callees), "platform_obligations": dict(hardware),
            "tcb_reasons": dict(reasons), "certificates": len(checks), "instructions": evidence}


def check_masks(words, work):
    """Prove residual inclusion for any fixed assignment of typed site slots."""
    values = ",\n  ".join(f"({a}, {b})" for a, b in words)
    source = f"""import Solver.Core.Semantic
import Solver.AxiomGate
open Solver.Core Solver.EndToEnd
set_option maxRecDepth 8192
def masks : List (Nat × Nat) := [
  {values}]
theorem residualSubset (slots : Array Assumption) {{i : Nat}} {{a : Assumption}}
    (h : (TcbLedger.mk slots (masks.map Prod.snd).toArray).lookup i = some a) :
    (TcbLedger.mk slots (masks.map Prod.fst).toArray).lookup i = some a :=
  checkMonotonic_sound (words := masks) (by decide +kernel) slots h
open Lean in
run_cmd do
  unless Klean.constantOk (← getEnv) ``residualSubset do
    throwError "AxiomGate rejected residualSubset"
"""
    path = work / "Residual.lean"
    path.write_text(source)
    subprocess.run(["lake", "env", "lean", "-j2", str(path.resolve())], cwd=ROOT, check=True)


def debt_kind(site, reason):
    """Primary local blocker. Binary correspondence is independent of local success."""
    text = uncomment(asm_text(site).lower())
    tokens = set(words(text))
    if reason in ("call", "callbr", "alternatives") or tokens & {"call", "callq", "jmp", "jmpq", "ret", "retq"}:
        return "ControlFlowLiftingDebt"
    if any(op + width in tokens for op in ("in", "out", "ins", "outs") for width in ("", "b", "w", "l")):
        return "MissingDeviceSemantics"
    if tokens & {"cli", "sti", "iret", "iretq", "pushf", "pushfq", "popf", "popfq", "hlt",
                 "int", "int3", "daifset", "daifclr"}:
        return "MissingInterruptSemantics"
    if broadcast_op(text.strip()):
        return "MissingPrivilegeSemantics"
    if reason in ("rdmsr", "wrmsr", "control-register") or tokens & {
            "stac", "clac", "invlpg", "invpcid", "swapgs", "syscall", "sysret", "sysretq",
            "lidt", "lidtq", "lgdt", "lgdtq", "sidt", "sidtq", "sgdt", "sgdtq", "wbinvd",
            "mrs", "msr", "eret", "%cr", "%db", "%dr"}:
        return "MissingPrivilegeSemantics"
    return "IsaContractDebt"


def compare_mapping(previous, current, words=None):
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
        if words is not None:
            bit = (n - 1) % 64
            if bit == 0:
                words.append([0, 0])
            words[-1][0] |= (a == TCB) << bit
            words[-1][1] |= (b == TCB) << bit
        retained += b == TCB
        removed += a == TCB and b != TCB
    return {"previous": retained + removed, "current": retained, "removed": removed}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    source = ap.add_mutually_exclusive_group(required=True)
    source.add_argument("sites", type=Path, nargs="?")
    source.add_argument("--linked", type=Path, help="check .text function entries in an x86-64 ELF")
    ap.add_argument("--ssa-dir", type=Path, help="pair linked effects and values with SSA from a complete IR snapshot")
    ap.add_argument("--snapshot-build", type=Path, help="identify SSA by compilation database")
    ap.add_argument("--load-bias", type=lambda x: int(x, 0), default=0, help="ET_DYN load bias")
    ap.add_argument("--json", type=Path, required=True)
    ap.add_argument("--mapping", type=Path, help="optional JSONL index by site")
    ap.add_argument("--previous-mapping", type=Path,
                    help="require the same ordered sites and preserve every prior discharge")
    ap.add_argument("--llvm-mc", default="llvm-mc")
    ap.add_argument("--lean-dir", type=Path, help="retain the generated certificate shards")
    args = ap.parse_args()
    if args.snapshot_build and not args.ssa_dir:
        ap.error("--snapshot-build requires --ssa-dir")
    if args.linked:
        import elf_projection
        if args.mapping or args.previous_mapping or args.lean_dir or args.load_bias < 0:
            ap.error("linked replay needs a nonnegative load bias and no inline site options")
        report = elf_projection.replay(args.linked, args.load_bias)
        if args.ssa_dir:
            elf_projection.pair(report, args.ssa_dir, args.snapshot_build)
        args.json.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report["tiers"]))
        print("LinkedBinaryClosed", report["LinkedBinaryClosed"])
        return
    if args.load_bias or args.ssa_dir:
        ap.error("--load-bias and --ssa-dir require --linked")
    with tempfile.TemporaryDirectory() as tmp, args.sites.open() as sites:
        work = args.lean_dir or Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryFile(mode="w+") as mapping:
            need_index = args.mapping or args.previous_mapping
            report = discharge(sites, work, args.llvm_mc, mapping if need_index else None)
            if args.previous_mapping:
                mapping.seek(0)
                with args.previous_mapping.open() as previous:
                    words = []
                    report["residual_comparison"] = compare_mapping(previous, mapping, words)
                check_masks(words, work)
            if args.mapping:
                mapping.seek(0)
                with args.mapping.open("w") as out:
                    out.writelines(mapping)
        args.json.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps(report["counts"]))


if __name__ == "__main__":
    main()
