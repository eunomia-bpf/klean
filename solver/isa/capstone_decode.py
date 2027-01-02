"""LLVM object emission and strict x86-64 decoding (Capstone 5, pyelftools)."""
from functools import lru_cache
from io import BytesIO
import subprocess

import capstone as cs
from capstone import x86
from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection


def assemble(source, mc="llvm-mc", arch="x86_64", features=()):
    """Assemble trusted source. Never treat a pending relocation as a zero."""
    cmd = [mc, "-triple=" + arch, "-filetype=obj", "-o", "-", *features]
    obj = subprocess.run(cmd, input=(source + "\n").encode(),
                         check=True, capture_output=True).stdout
    if not isinstance(obj, bytes) or not obj.startswith(b"\x7fELF"):
        raise ValueError("expected an ELF object")
    elf = ELFFile(BytesIO(obj))
    index = elf.get_section_index(".text")
    if index is None or any(isinstance(s, RelocationSection) and s["sh_info"] == index
                            and s.num_relocations() for s in elf.iter_sections()):
        raise ValueError("missing or unresolved .text")
    return elf.get_section(index).data()


@lru_cache(maxsize=1)
def _decoder():
    decoder = cs.Cs(cs.CS_ARCH_X86, cs.CS_MODE_64)
    decoder.detail = True
    decoder.syntax = cs.CS_OPT_SYNTAX_ATT
    return decoder


def decode(data, address=0):
    """Return detailed CsInsn objects in AT&T order, or reject the whole buffer."""
    insns = tuple(_decoder().disasm(data, address))
    if not insns or sum(i.size for i in insns) != len(data):
        raise ValueError("empty, truncated or unknown x86 instruction")
    return insns


def decode_one(data, address=0):
    insn, = decode(data, address)
    return insn


def classify(insn):
    """Return the instruction family independently of operand formatting."""
    if cs.CS_GRP_CALL in insn.groups:
        return "call"
    if cs.CS_GRP_JUMP in insn.groups:
        return "jump"
    # Capstone 5 does not mark all ring-zero instructions (notably RDMSR).
    if cs.CS_GRP_PRIVILEGE in insn.groups or insn.id in (
            x86.X86_INS_RDMSR, x86.X86_INS_WRMSR, x86.X86_INS_CLI,
            x86.X86_INS_STI, x86.X86_INS_HLT):
        return "privileged"
    if insn.prefix[0] == x86.X86_PREFIX_LOCK:
        return "lock"
    if insn.prefix[0] == x86.X86_PREFIX_REP:
        return "rep"
    for operand in insn.operands:
        if operand.type == x86.X86_OP_MEM and operand.mem.segment in (x86.X86_REG_FS, x86.X86_REG_GS):
            return insn.reg_name(operand.mem.segment)
    return insn.insn_name()


def _operand(insn, operand):
    """Render the canonical decimal operands produced by discharge."""
    if operand.type == x86.X86_OP_REG:
        return "%" + insn.reg_name(operand.reg)
    if operand.type == x86.X86_OP_IMM:
        value = operand.imm
        if cs.CS_GRP_BRANCH_RELATIVE in insn.groups:
            return str(value - insn.address - insn.size)
        if insn.id == x86.X86_INS_TEST and operand.size == 1 and value >= 128:
            value -= 256
        return "$" + str(value)
    if operand.type != x86.X86_OP_MEM:
        raise ValueError("unexpected x86 operand")
    mem = operand.mem
    segment = f"%{insn.reg_name(mem.segment)}:" if mem.segment else ""
    # The implicit string destination uses ES even in long mode.
    if mem.base == x86.X86_REG_RDI and insn.id in (
            x86.X86_INS_MOVSB, x86.X86_INS_MOVSW, x86.X86_INS_MOVSD, x86.X86_INS_MOVSQ,
            x86.X86_INS_STOSB, x86.X86_INS_STOSW, x86.X86_INS_STOSD, x86.X86_INS_STOSQ):
        segment = "%es:"
    base = "%" + insn.reg_name(mem.base) if mem.base else ""
    if mem.index:
        base += f",%{insn.reg_name(mem.index)},{mem.scale}"
    disp = str(mem.disp) if mem.disp or not base else ""
    return segment + disp + (f"({base})" if base else "")


# Capstone 5.0.7 lacks these operand-free instructions. Require an exact match.
_FIXED = {"serialize": b"\x0f\x01\xe8", "invlpgb": b"\x0f\x01\xfe", "tlbsync": b"\x0f\x01\xff"}


def check_encoding(asm, data):
    """Compare one complete instruction with the canonical certificate input."""
    if asm in _FIXED:
        if data != _FIXED[asm]:
            raise ValueError(f"round trip failed for {asm}")
        return
    insn = decode_one(data)
    args = [_operand(insn, op) for op in insn.operands]
    # In AT&T mode Capstone 5 lists the accumulator only in regs_read.
    if insn.id in (x86.X86_INS_STOSB, x86.X86_INS_STOSW, x86.X86_INS_STOSD, x86.X86_INS_STOSQ):
        if len(args) == 1:
            args.insert(0, "%" + insn.reg_name(insn.regs_read[0]))
    operands = ", ".join(args)
    decoded = insn.mnemonic + (" " + operands if operands else "")
    if decoded != asm:
        raise ValueError(f"round trip failed for {asm}: {decoded}")
