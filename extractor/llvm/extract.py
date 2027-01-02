#!/usr/bin/env python3
"""Generic compilation-database to LLVM IR SSA extractor for klean.

Reads a build directory's `compile_commands.json` (no
hardcoded target paths or configuration lists), re-emits each translation unit as textual
LLVM IR (`-S -emit-llvm`) into an ephemeral work directory, parses all defined
functions into a structured SSA form matching `Klean/Llvm/Syntax.lean`, and
reports extraction coverage, per-function AST hashes, call graph,
inline-asm and atomic counts. The JSON `calls` list identifies each non-assembly
call by source, caller, block and instruction index. An indirect call has a
null callee, its LLVM operand and an optional list of !callees symbols.
The JSON `gep_fields` list records resolved
struct member paths with bit offsets relative to the struct. Byte offsets
through anonymous structures use the promoted C member name. Constant array
subscripts stay on the member, e.g. ["table[1][2]", "value"]. A "dbg_load"
path uses the declared pointee type of a loaded pointer. Its offset is
relative to that pointee. A "dbg_frame" path disambiguates conflicting
types by the GEP's inline instance. These are debug annotations only and do not
affect execution or function hashes.

Usage:
  python3 extractor/llvm/extract.py --build-dir /path/to/build \
      [--work-dir DIR] [--jobs N] [--emit-lean OUT.lean] [--json OUT.json] [--asm-jsonl SITES.jsonl]

--layout-jsonl streams module-local LLVM type bodies and DWARF types, member
offsets and storage sizes in bits. Missing debug sizes remain unspecified.
--asm-jsonl streams one EnvSpec.Asm.Site per line with source and function.
The same sites accompany each function in --emit-lean output. Kinds describe
instruction syntax only. Unknown templates still require explicit contracts.
--pack reads the [asm_globals] bindings from a TOML resource pack. Without
a binding, a GS-relative counter access has no inferred resource role.

JSON function_hashes keys use percent-encoded LLVM symbol spelling, an @,
then the exact compilation database file (split at the first @). These are
coverage fingerprints only. With multiple IR inputs, --emit-lean groups
fn_ and asmSites_ declarations by source under Unit_<UTF-8 hex of file>.
Single inputs keep the flat namespace. See lean_symbol for escaped suffixes.

Commands in the compilation database are trusted. By default each invocation
refreshes the selected IR, including when the work directory already exists.
Use --ccache-dir DIR for optional local preprocessor-mode reuse with Clang,
--emit-only to feed downstream checks without parsing twice, or --ir-only
to explicitly trust a previously emitted snapshot without running a compiler.
Use a dedicated work directory. Only use a snapshot after a successful run.
Select downstream inputs from the same database, since files outside the
selection (including after --limit) are left alone. Expand compiler response
files before replay. Omit --ccache-dir when exact debug data depends on
inputs invisible to the preprocessor, such as comments in checksummed files.
Standalone assembly sources (.S and .s) do not produce LLVM modules.

Target conventions are supplied exclusively by declarative packs.
"""
import argparse
import concurrent.futures
import contextlib
import hashlib
import json
import os
from pathlib import Path
from functools import lru_cache
import shlex
import subprocess
import sys
import tempfile
import time
from collections import Counter
from urllib.parse import quote

from pack import read_pack

# ---------------------------------------------------------------- re-emission


def ir_command(cmd_str, out_ll):
    toks = shlex.split(cmd_str) if isinstance(cmd_str, str) else cmd_str
    if not toks:
        raise ValueError("missing compile command")
    for t in toks:
        if t.startswith(("-Wp,-MD,", "-Wp,-MMD,")) and t.count(",") != 2:
            raise ValueError("separate dependency output from other -Wp options")
    out = []
    i = 0
    has_emit = False
    while i < len(toks):
        t = toks[i]
        # Compilation databases often direct dependency files back into the
        # original build. IR replay needs only the requested textual output.
        if t in ("-MD", "-MMD", "-MP", "-MG") or t.startswith(("-Wp,-MD,", "-Wp,-MMD,")):
            i += 1
            continue
        if t in ("-MF", "-MT", "-MQ", "-MJ"):
            i += 2
            continue
        if t.startswith(("-MF", "-MT", "-MQ", "-MJ")):
            i += 1
            continue
        if t == "-c":
            out += ["-S", "-emit-llvm"]
            has_emit = True
            i += 1
            continue
        if t == "--":
            break
        if t.startswith("@"):
            raise ValueError("expand response files before replay")
        if t in ("-S", "-emit-llvm", "-save-temps") or t.startswith("-save-temps="):
            i += 1
            continue
        if t in ("-o", "--output", "-serialize-diagnostics", "--serialize-diagnostics"):
            i += 2
            continue
        out.append(t)
        i += 1
    if not has_emit:
        out += ["-S", "-emit-llvm"]
    # Clang uses the last output option, including for joined -oFILE.
    return out + ["-o", out_ll] + toks[i:]


def emit_ll(cmd_str, build_dir, out_ll, ccache_dir=None):
    """Publish a single complete Clang module, never a partial compiler output."""
    out_ll = os.path.abspath(out_ll)
    try:
        with tempfile.TemporaryDirectory(dir=os.path.dirname(out_ll)) as stage:
            tmp = os.path.join(stage, "unit.ll")
            cmd = ir_command(cmd_str, tmp)
            env = None
            if ccache_dir:
                # Re-run preprocessing even on hits, including include search
                # and __has_include. Do not inherit remote stores or sloppiness.
                env = {k: v for k, v in os.environ.items() if not k.startswith("CCACHE_")}
                env.update(CCACHE_DIR=os.path.abspath(ccache_dir), CCACHE_CONFIGPATH=os.devnull,
                           CCACHE_NODIRECT="1", CCACHE_COMPILERCHECK="content")
                if os.path.basename(cmd[0]) != "ccache":
                    cmd.insert(0, "ccache")
            r = subprocess.run(cmd, cwd=build_dir, env=env, capture_output=True,
                               text=True, errors="replace")
            if r.returncode:
                return r.returncode, r.stderr[:400]
            if not os.path.isfile(tmp) or not os.path.getsize(tmp):
                return 1, "no LLVM IR produced"
            with open(tmp, "rb") as module:
                if not module.read(32).startswith((b"; ModuleID =", b"source_filename =")):
                    return 1, "expected Clang textual LLVM IR"
            os.replace(tmp, out_ll)
    except (OSError, ValueError) as exc:
        return 1, str(exc)
    return 0, ""


def ll_path(work, e):
    f = e["file"]
    rel = f.lstrip("/").replace("/", "_")
    return os.path.join(work, rel + ".ll")


# ---------------------------------------------------------------- IR parsing


_READER = Path(__file__).resolve().parent / "cpp" / "klean_ir_dump"


def _read(path="-", data=None, *args):
    if not _READER.is_file():
        subprocess.run(["make", "-C", _READER.parent], check=True, stdout=sys.stderr)
    cmd = [_READER, path, *args]
    res = subprocess.run(cmd, input=data, capture_output=True)
    if res.returncode:
        raise ValueError(res.stderr.decode(errors="replace") or f"LLVM reader exited {res.returncode}")
    return json.loads(res.stdout)


@lru_cache(maxsize=2)
def _module(text):
    return _read("-", text.encode() if isinstance(text, str) else text, "--source")


# Public string constants interpolated by existing callers outside this module.
QUOTED = r'"(?:[^"\\]|\\.)*"'
SYMBOL = rf'(?:{QUOTED}|[A-Za-z0-9_.$-]+)'
STORED = rf"%{SYMBOL}|-?[0-9]+|null|zeroinitializer|undef|poison|true|false"


def _integer(t):
    return t.startswith("i") and t[1:].isdigit() and t[1] != "0"


def _decimal(s):
    return s.removeprefix("-").isdigit()


def _array(s):
    if s.startswith("[") and s.endswith("]"):
        n, sep, item = s[1:-1].partition(" x ")
        if sep and n.isdigit():
            return s, n, item


def _ptr(t):
    if t == "ptr":
        return t, "0"
    if t.startswith("ptr addrspace(") and t.endswith(")") and t[14:-1].isdigit():
        return t, t[14:-1]


def _symbol(name):
    if name.startswith('"'):
        return len(name) >= 2 and name.endswith('"') and '"' not in name[1:-1]
    return bool(name) and name.isascii() and all(c.isalnum() or c in "_.$-" for c in name)


def _register(s):
    return s.startswith("%") and _symbol(s[1:])


def _stored(s):
    return _register(s) or _decimal(s) or s in ("null", "zeroinitializer", "undef", "poison", "true", "false")


def decode_hex_escapes(text):
    out = []
    i = 0
    while i < len(text):
        if text[i] == "\\":
            if text.startswith("\\\\", i):
                i += 1
            elif i + 2 < len(text) and all(c in "0123456789abcdefABCDEF" for c in text[i+1:i+3]):
                out.append(chr(int(text[i+1:i+3], 16)))
                i += 3
                continue
        out.append(text[i])
        i += 1
    return "".join(out)


def global_name(symbol):
    if not symbol.startswith('"'):
        return symbol
    data = symbol[1:-1].encode().decode("latin1")
    return decode_hex_escapes(data).encode("latin1").decode(errors="surrogateescape")


def symbol_identity(symbol):
    return symbol.isdigit(), global_name(symbol)


# Compatibility for downstream consumers of printed operands and source spans.
def _positions(s, depth=0):
    quote = escaped = False
    for i, c in enumerate(s):
        if quote:
            if not escaped and c == '"':
                quote = False
            escaped = c == "\\" and not escaped
        elif c == '"':
            quote = True
        else:
            if c in "([{<":
                depth += 1
            elif c in ")]}>":
                depth -= 1
            yield i, c, depth


def split_top(s, sep=","):
    cuts = [-1, *(i for i, c, d in _positions(s) if not d and c == sep), len(s)]
    return [s[a+1:b] for a, b in zip(cuts, cuts[1:])]


def strip_comment(s):
    """Remove each line's comment while preserving quoted semicolons."""
    def code(line):
        return line[:next((i for i, c, _ in _positions(line) if c == ";"), len(line))]
    return "\n".join(map(code, s.split("\n")))


def closing_paren(body, start):
    return next((start+i for i, c, d in _positions(body[start:], 1) if c == ")" and not d), None)


def read_ty(s, i):
    start = i + len(s[i:]) - len(s[i:].lstrip())
    tail = s[start:]
    end = next((j for j, c, d in _positions(tail) if not d and (c.isspace() or c == ",")), len(tail))
    if tail.startswith("ptr addrspace(") and ")" in tail:
        end = tail.index(")") + 1
    return tail[:end], start + end


class _Span:
    def __init__(self, value, a, b):
        self.value, self.a, self.b = value, a, b

    def start(self):
        return self.a

    def end(self):
        return self.b

    def __getitem__(self, key):
        return self.value


def _references(line, sigils):
    for i, char, _ in _positions(line):
        if char in sigils:
            end = i+1
            if line.startswith('"', end):
                end = line.find('"', end+1)+1
            else:
                while end < len(line) and (line[end].isalnum() or line[end] in "_.$-"):
                    end += 1
            if end > i+1:
                yield _Span(line[i:end], i, end)


def global_references(line):
    return _references(line, "@")


class CALL_TARGET:
    @staticmethod
    def finditer(body):
        for span in _references(body, "%@"):
            if body[span.b:].lstrip().startswith("("):
                span.b = body.index("(", span.b)+1
                yield span


class DEF_RE:
    @staticmethod
    def match(line):
        target = next(CALL_TARGET.finditer(line), None)
        if target and (end := closing_paren(line, target.end())) is not None:
            return _Span(line[target.end():end], target.end(), end)


class INLINE_ASM:
    @staticmethod
    def search(line):
        return " asm " in line


class DEBUG_CALL:
    @staticmethod
    def match(line):
        return line.removeprefix("tail ").startswith(tuple("call void @llvm.dbg." + k + "("
                                                         for k in ("value", "assign", "declare", "label")))


def strip_attrs(p):
    p = p.strip()
    while p:
        word, end = read_ty(p, 0)
        if word.partition("(")[0] not in SKIP_PARAM_ATTRS:
            break
        p = p[end:].strip()
        if word == "align":
            p = p.partition(" ")[2].strip()
    return p


def pointer_operand(ty, value):
    if value.startswith("blockaddress(") and value.endswith(")"):
        return "blockaddress:" + value[:-1].partition("%")[2]
    if _stored(value) and not _decimal(value) or value.startswith("@") and _symbol(value[1:]):
        return value
    if value.startswith("inttoptr (") and value.endswith(f" to {ty})"):
        t, _, literal = value[10:].partition(" to ")[0].partition(" ")
        if _integer(t) and _decimal(literal):
            return str(int(literal) % (1 << min(64, int(t[1:]))))


def asm_text(site):
    return decode_hex_escapes(site["text"])



SKIP_PARAM_ATTRS = {
    "noundef", "nonnull", "nofree", "nosync", "nomerge", "signext", "zeroext",
    "inreg", "byval", "byref", "sret", "align", "dereferenceable", "range",
    "captures", "nocapture", "readonly", "readnone", "writeonly", "returned",
    "immarg", "swiftself", "swifterror", "nest", "elementtype", "noalias",
    "inalloca", "preallocated", "alignstack", "allocalign", "allocptr",
    "noundef", "dead_on_unwind", "writable", "nofpclass", "initializes",
}


def asm_decoded_ok(text):
    """True when decoded assembly uses only assembler-safe bytes.

    Clang's assembler accepts only space, tab, newline and carriage return
    as whitespace; any other decoded control byte (for example U+00A0 from
    ``\\A0``) or byte above ``\\x7e`` is rejected. Both ``asm_kind`` and
    ``asm_selector`` must see the same verdict, or a malformed template can
    still be specialized by pack rules after the ISA recognizer refused it.
    """
    return all(ord(c) < 0x7f and (c >= " " or c in "\t\n\r") for c in text)


def asm_global_rules(table):
    """Map exact printed LLVM global names (without @) to counter roles."""
    if not isinstance(table, dict) or not table:
        raise ValueError("expected a nonempty [asm_globals] table")
    rules = {}
    for name, role in table.items():
        if not _symbol(name) or role != "preempt":
            raise ValueError(f"invalid asm_globals binding: {name} = {role!r}")
        rules["asm_globals", name] = role
    return rules


def asm_selector(site):
    """Return a syntax selector independent of the currently loaded pack."""
    fallback = ("asm", site["kind"])
    if (site["kind"] != "unknown" or site["triple"].partition("-")[0] != "x86_64"
            or "inteldialect" in site["flags"]):
        return fallback
    text = asm_text(site)
    if not asm_decoded_ok(text):
        return fallback
    text = text.strip().lower().rstrip(";").strip()
    if "%gs:" not in text:
        return fallback
    # Template slots count register outputs and labels. LLVM call arguments
    # skip those slots, but do include indirect outputs such as =*m.
    inputs = iter(site["operands"])
    for i, constraint in enumerate(site["constraints"].split(",")):
        if constraint.startswith(("~", "!")) or (
                constraint.startswith("=") and "*" not in constraint):
            continue
        operand = next(inputs, "")
        symbol = operand.partition(" @")[2]
        if "*" not in constraint or not _symbol(symbol) or "\n" in text or "\r" in text:
            continue
        words = text.split(None, 1)
        if len(words) != 2 or not words[0].endswith(("l", "q")):
            continue
        op, args = words[0][:-1], words[1]
        mem = f"%gs:${i}"
        lhs, comma, rhs = args.partition(",")
        if op in ("inc", "dec") and args == mem:
            pass
        elif op in ("add", "sub", "xadd", "cmpxchg", "and", "or") and lhs and ";" not in lhs and rhs.lstrip() == mem:
            pass
        elif op == "mov" and lhs == mem and comma and rhs.lstrip().startswith("$") and rhs.lstrip()[1:].isdigit():
            op = "read"
        else:
            continue
        return ("asm_globals", symbol, op)
    return fallback


def selected_kind(selector, rules):
    """Only a declared counter can specialize a GS-relative operation."""
    if selector[0] == "asm":
        return selector[1]
    role = rules.get(selector[:2])
    return role + selector[2].capitalize() if role else "unknown"


def asm_kind(site):
    """Decode single-instruction templates in the module's target dialect."""
    arch = site["triple"].partition("-")[0]
    # Decode byte escapes first so e.g. `\0A\09` counts as the blank
    # template it is; a decoded literal backslash (from `\\`) stays nonblank.
    if (not asm_text(site).strip() and "memory" in site["clobbers"]
            and "sideeffect" in site["flags"]):
        return "emptyMemoryClobber"
    text = asm_text(site)
    if not asm_decoded_ok(text):
        return "unknown"
    text = text.strip().lower().rstrip(";").strip()
    if arch == "x86_64":
        simple = {"cli": "x86Cli", "sti": "x86Sti", "mfence": "x86Mfence"}
        if text in simple:
            return simple[text]
        if text.startswith("lock") and text[4:5] in (" ", "\t", ";", "\r", "\n"):
            rest = text[4:].lstrip().removeprefix(";").lstrip()
            words = rest.split(None, 1)
            if len(words) == 2 and not any(c in rest for c in ";\r\n#"):
                for op in ("cmpxchg", "xadd", "add", "sub", "inc", "dec", "and", "or", "xor", "bts", "btr", "btc"):
                    if words[0].startswith(op) and (words[0][len(op):] in ("", "b", "w", "l", "q")
                                                   or words[0] in ("cmpxchg8b", "cmpxchg16b")):
                        return {"xadd": "x86LockXadd", "cmpxchg": "x86LockCmpxchg"}.get(op, "x86LockRmw")
    elif arch == "aarch64":
        lines = text.splitlines()
        words = text.split()
        directive = words[:2] == [".arch_extension", "lse"]
        if len(lines) > 1 and (len(lines) != 2 or lines[0].split() != [".arch_extension", "lse"]):
            return "unknown"
        if directive:
            words = words[2:]
        if len(words) >= 2 and ";" not in text:
            for op in ("cas", "swp", "ldadd", "ldclr", "ldeor", "ldset", "stadd", "stclr", "steor", "stset"):
                mods = ("", "l") if op.startswith("st") else ("", "a", "l", "al")
                if any(words[0] == op + mod + width for mod in mods for width in ("", "b", "h")):
                    return "armLse"
        if words and not directive:
            if len(words) == 1 or len(words) == 2 and words[1].replace("_", "").isalnum():
                return {"dmb": "armDmb", "dsb": "armDsb", "isb": "armIsb"}.get(words[0], "unknown")
            if words[0] == "msr":
                return {"daifset,#2": "armIrqMask", "daifclr,#2": "armIrqUnmask"}.get("".join(words[1:]), "unknown")
    return "unknown"


def resolve_alloca_ty(ty, types, active=frozenset()):
    """Expand named elements inside arrays and records, leaving cycles unresolved.

    Iterative so a deep named-type chain does not hit the recursion limit.
    `active` is the chain of named types currently being expanded; a name
    already on the chain is left unresolved, as before.
    """
    if not isinstance(ty, str) or "%" not in ty:
        return ty
    # Stack of actions, evaluated last-in-first-out; each action appends
    # exactly one result. Rebuild actions sit below their child actions
    # so they run once every child result is on the stack.
    stack = [("eval", ty, active)]
    results = []
    while stack:
        action = stack.pop()
        if action[0] == "array":
            results.append(f"[{action[1]} x {results.pop()}]")
        elif action[0] == "record":
            fields = [results.pop() for _ in range(action[1])][::-1]
            results.append("{ " + ", ".join(fields) + " }")
        else:
            _, payload, act = action
            if payload in types and payload not in act:
                stack.append(("eval", types[payload], act | {payload}))
            elif m := _array(payload):
                stack.append(("array", m[1]))
                stack.append(("eval", m[2], act))
            elif payload.startswith("{") and payload.endswith("}"):
                fields = split_top(payload[1:-1])
                stack.append(("record", len(fields)))
                for f in reversed(fields):
                    stack.append(("eval", f.strip(), act))
            else:
                results.append(payload)
    return results[0]


def has_nested_name(ty, types, nested=False, active=frozenset()):
    """Whether an array or record reaches another named type."""
    stack = [(ty, nested, active)]
    while stack:
        payload, inner, act = stack.pop()
        if payload in types:
            if inner or payload not in act:
                if inner:
                    return True
                stack.append((types[payload], False, act | {payload}))
            continue
        if m := _array(payload):
            stack.append((m[2], True, act))
        elif payload.startswith("{") and payload.endswith("}"):
            for f in split_top(payload[1:-1]):
                stack.append((f.strip(), True, act))
    return False

def integral_pointer(abi, space):
    return abi is None or (space not in abi.non_integral and
                           abi.pointers.get(space, abi.pointers[0])[0] == 64)


def map_block_refs(ins, ref):
    """Apply `ref` to every block operand of a parsed instruction."""
    op = ins["op"]
    for key in {"br": ("target",), "cbr": ("t", "f"),
                "switch": ("default",), "callbr": ("t",)}.get(op, ()):
        ins[key] = ref(ins[key])
    if op == "switch":
        ins["cases"] = [(value, ref(to)) for value, to in ins["cases"]]
    elif op == "callbr":
        ins["other"] = [ref(to) for to in ins["other"]]
    elif op == "phi":
        ins["incoming"] = [(value, ref(pred)) for value, pred in ins["incoming"]]
    elif "targets" in ins:  # an unsupported `indirectbr`
        ins["targets"] = [ref(to) for to in ins["targets"]]


def block_label(spelled):
    """One spelling per LLVM block identity, for a definition or a reference.

    `a`, `"a"` and `"\\61"` are one name. An unquoted number is a slot, which
    differs from the quoted name with the same digits. Names take the
    spelling LLVM prints: quotes only where the name needs them.
    """
    if not spelled.startswith('"'):
        if spelled.isdigit():
            return str(int(spelled))
        name = spelled.encode()
    else:
        name = global_name(spelled).encode(errors="surrogateescape")
    if name and not name[:1].isdigit() and name.isascii() and _symbol(name.decode()) and not name.startswith(b'"'):
        return name.decode()
    return '"' + "".join(chr(c) if 32 <= c < 127 and c not in b'"\\' else f"\\{c:02X}"
                         for c in name) + '"'


def normalize_blocks(blocks):
    """Reserve entry for replay without capturing undefined or ambiguous edges."""
    if not blocks:
        return None
    labels = [block_label(label) for label, _ in blocks]
    counts = Counter(labels)
    fresh = "entry"
    if "entry" in labels[1:]:
        n = 1
        while f"entry.{n}" in counts:
            n += 1
        fresh = f"entry.{n}"

    def ref(operand):
        label = block_label(operand[1:])
        reserved = label == "entry" or label.startswith("entry.") and label[6:].isdigit()
        if counts[label] > 1 or (not counts[label] and reserved):
            return "%#unresolved." + label
        return "%" + (fresh if label == "entry" else label)

    for i, (label, (_, insns)) in enumerate(zip(labels, blocks)):
        name = fresh if label == "entry" else label
        blocks[i] = (name if i else "entry", insns)
        for ins in insns:
            map_block_refs(ins, ref)
    return None if labels[0] == "entry" else "%" + labels[0]


QUALIFIERS = {"DW_TAG_typedef", "DW_TAG_const_type", "DW_TAG_volatile_type",
              "DW_TAG_restrict_type", "DW_TAG_atomic_type"}


class DebugFields:
    """Resolve exact member starts in the module-local metadata graph."""

    def __init__(self, lines):
        data = lines if isinstance(lines, dict) else _module("\n".join(lines))
        self.nodes = data["nodes"]
        self.types = data["types"]
        self.elements = {k: ", ".join(v) for k, v in data["lists"].items()}
        self.records, self.counts, self.context, self.named = {}, {}, {}, {}
        for ref, node in self.nodes.items():
            kind = node["kind"]
            self.context[ref] = kind, node
            if node.get("tag") == "DW_TAG_structure_type" and "name" in node and "elements" in node:
                self.named.setdefault("%struct." + node["name"], []).append(ref)
            if (kind == "DISubrange" and node.get("count", "").isdigit()
                    and set(node) <= {"count", "kind", "lowerBound"} and int(node["count"]) > 0 and node.get("lowerBound", "0") == "0"):
                self.counts[ref] = int(node["count"])
        self.abi = DataLayout(data, self.types)
        self.pointer_bits = str(self.abi.pointers[0][0])

    def node(self, ref):
        return self.nodes.get(ref, {})

    def unwrap(self, ref):
        seen = set()
        while self.node(ref).get("tag") in QUALIFIERS:
            if ref in seen:
                return None
            seen.add(ref)
            ref = self.node(ref).get("baseType")
        return ref

    def scope_chain(self, raw):
        scopes = set()
        while scope := raw.get("scope"):
            if scope in scopes:
                return None
            scopes.add(scope)
            kind, raw = self.context.get(scope, (None, ""))
            if kind == "DISubprogram":
                return scope, scopes
            if kind not in ("DILexicalBlock", "DILexicalBlockFile"):
                return None

    def frame(self, location):
        """Use the exact call site ID, including nested inline history."""
        seen = set()
        frame = None
        while location:
            kind, raw = self.context.get(location, (None, ""))
            if kind != "DILocation" or location in seen:
                return None
            seen.add(location)
            chain = self.scope_chain(raw)
            if not chain:
                return None
            program, scopes = chain
            location = raw.get("inlinedAt")
            if frame is None:
                frame = (program, location), scopes
        return frame

    def frame_bindings(self, entries):
        """Never choose between conflicting types in the same instance."""
        frames = {}
        for ref, scope, line in entries:
            context = self.frame(line)
            if not context:
                return {}
            key, visible = context
            if scope not in visible:
                return {}
            types, scopes = frames.setdefault(key, (set(), set()))
            types.add(ref)
            scopes.add(scope)
        return {key: (next(iter(types)), scopes) for key, (types, scopes) in frames.items()
                if len(types) == 1}


    def bindings(self, body):
        refs = {}
        for reg, local, is_value, location in body["bindings"]:
            ref = self.unwrap(self.node(local).get("type"))
            # A declaration describes storage, a value describes the pointer.
            if is_value:
                ptr = self.node(ref)
                if ptr.get("tag") != "DW_TAG_pointer_type":
                    ref = None
                else:
                    ref = self.unwrap(ptr.get("baseType"))
            refs.setdefault(reg, []).append((ref, self.node(local).get("scope"), location))
        bindings, frames = {}, {}
        for reg, entries in refs.items():
            types = {ref for ref, _, _ in entries}
            # Keep conflicts explicit for pointer loads. A frame-specific
            # binding applies only at the instruction with that location.
            bindings[reg] = next(iter(types)) if len(types) == 1 else None
            if len(types) > 1 and (scoped := self.frame_bindings(entries)):
                frames[reg] = scoped
        return bindings, frames, body["locations"]


    def loaded_bindings(self, blocks, bindings):
        """Follow SSA pointer loads from known storage, independent of block order."""
        offsets = {}
        loads = []
        for _, instructions in blocks:
            for ins in instructions:
                result = ins["result"]
                if not result or result in bindings:
                    continue
                if ins["op"] == "gep" and ins["elem"] == "i8" and len(ins["steps"]) == 1:
                    index = ins["steps"][0][1]
                    if index.isdigit():
                        offsets[result] = ins["base"], int(index) * 8
                elif ins["op"] == "load" and (mem := memory_operands(ins["raw"])) and mem[0] == "ptr":
                    loads.append((result, mem[2]))

        uses = {}
        for result, address in loads:
            base, bits = offsets.get(address, (address, 0))
            uses.setdefault(base, []).append((result, bits))
        pending = [(reg, bindings[reg]) for reg in uses if reg in bindings]
        inferred = {}
        while pending:
            reg, ref = pending.pop()
            for result, bits in uses.get(reg, ()):
                if result in inferred:
                    continue
                storage = self.locate(ref, bits, pointer=True)
                if storage:
                    pointee = self.unwrap(self.node(storage[1]).get("baseType"))
                    if pointee:
                        inferred[result] = pointee
                        pending.append((result, pointee))
        return inferred

    def members(self, ref):
        if ref in self.records:
            return self.records[ref]
        node = self.node(ref)
        if node.get("tag") != "DW_TAG_structure_type":
            return []
        elements = self.elements.get(node.get("elements"))
        if not elements:
            return []
        fields = []
        for member in elements.split(","):
            field = self.node(member.strip())
            if field.get("tag") != "DW_TAG_member" or field.get("scope", ref) != ref:
                return []
            offset, size = field.get("offset", "0"), field.get("size", "0")
            if not offset.isdigit() or not size.isdigit():
                return []
            fields.append((int(offset), int(size), field))
        self.records[ref] = fields
        return fields

    def array_element(self, array, size, bits):
        """Invert fixed, zero-based C dimensions only with exact storage sizes."""
        ranges = self.elements.get(array.get("elements"))
        if (not ranges or array.get("size") != str(size)
                or array.keys() & {"dataLocation", "rank", "bitStride", "allocated", "associated"}
                or "DIFlagVector" in array.get("flags", "")):
            return None
        subscripts = []
        for bound in ranges.split(","):
            count = self.counts.get(bound.strip())
            if not count or size % count:
                return None
            size //= count
            index, bits = divmod(bits, size)
            subscripts.append(f"[{index}]")
        elem = self.unwrap(array.get("baseType"))
        if self.node(elem).get("size") != str(size):
            return None
        return "".join(subscripts), elem, bits

    def locate(self, ref, bits, *, pointer=False):
        """Find the shortest named path, or descend to an exact pointer slot."""
        path = []
        seen = set()
        while ref and ref not in seen:
            seen.add(ref)
            if pointer:
                node = self.node(ref)
                if node.get("tag") == "DW_TAG_pointer_type":
                    if (not bits and node.get("size") == self.pointer_bits
                            and node.get("dwarfAddressSpace", "0") == "0"):
                        return path, ref
                    return None
            matches = [(start, size, field) for start, size, field in self.members(ref)
                       if start <= bits < start + size]
            if len(matches) != 1:
                return None
            start, size, field = matches[0]
            if "DIFlagBitField" in field.get("flags", ""):
                return None
            bits -= start
            ref = self.unwrap(field.get("baseType"))
            if pointer and self.node(ref).get("size") != str(size):
                return None
            if not field.get("name"):
                # An anonymous struct promotes its members. A union cannot
                # identify its active alternative from a byte offset.
                inner = self.node(ref)
                if inner.get("tag") != "DW_TAG_structure_type" or inner.get("size") != str(size):
                    return None
                continue
            path.append(field["name"])
            if not bits and not pointer:
                return path, ref
            inner = self.node(ref)
            if inner.get("tag") == "DW_TAG_array_type":
                element = self.array_element(inner, size, bits)
                if not element:
                    return None
                suffix, ref, bits = element
                path[-1] += suffix
                if not bits and not pointer:
                    return path, ref

    def typed_path(self, ty, indices):
        # Only use ordinals when every LLVM slot corresponds to one C member.
        # Explicit padding, packed bit fields and type-name collisions invalidate
        # this correspondence. Implicit padding is reflected in DWARF offsets.
        path, bits = [], 0
        for index in indices:
            refs = self.named.get(ty, [])
            layout = self.types.get(ty, "")
            if len(refs) != 1:
                return None
            if layout.startswith("<{") and layout.endswith("}>"):
                layout = layout[1:-1]
            if not layout.startswith("{") or not layout.endswith("}"):
                return None
            slots = [s.strip() for s in split_top(layout[1:-1])]
            fields = self.members(refs[0])
            if len(slots) != len(fields) or index >= len(fields):
                return None
            physical = self.abi.layout(ty)
            if physical and (self.node(refs[0]).get("size") != str(physical["size_bits"])
                             or [(m["offset_bits"], m["size_bits"]) for m in physical["members"]]
                             != [(o, n) for o, n, _ in fields]):
                return None
            end = 0
            for slot, (offset, size, field) in zip(slots, fields):
                if not size or offset < end or "DIFlagBitField" in field.get("flags", ""):
                    return None
                end = offset + size
                if slot == "ptr":
                    base = self.node(self.unwrap(field.get("baseType")))
                    if base.get("tag") != "DW_TAG_pointer_type":
                        return None
                elif slot.startswith("%struct."):
                    if self.named.get(slot) != [self.unwrap(field.get("baseType"))]:
                        return None
                elif slot != f"i{size}":
                    return None
            start, _, field = fields[index]
            if not field.get("name"):
                return None
            path.append(field["name"])
            bits += start
            ty = slots[index]
        return path, bits

    def annotate(self, body, blocks):
        bindings = None
        for _, instructions in blocks:
            for ins in instructions:
                if ins["op"] != "gep":
                    continue
                ty, steps = ins["elem"], ins["steps"]
                if ty == "i8" and len(steps) == 1 and steps[0][1].isdigit():
                    if bindings is None:
                        bindings, frames, locations = self.bindings(body)
                        loaded = self.loaded_bindings(blocks, bindings)
                    base = ins["base"]
                    ref = bindings.get(base, loaded.get(base))
                    via = "dbg_load" if base in loaded else "dbg"
                    if base in frames and (context := self.frame(locations.get(ins["result"]))):
                        key, scopes = context
                        if (entry := frames[base].get(key)) and scopes & entry[1]:
                            ref, via = entry[0], "dbg_frame"
                    name = self.node(ref).get("name")
                    bits = int(steps[0][1]) * 8
                    member = self.locate(ref, bits) if name and bits else None
                    if member:
                        ins["field"] = dict(struct=name, path=member[0], offset_bits=bits, via=via)
                elif (ty.startswith("%struct.") and len(steps) > 1
                      and all(t == "i32" and v.isdigit() for t, v in steps[1:])):
                    result = self.typed_path(ty, [int(v) for _, v in steps[1:]])
                    if result:
                        path, bits = result
                        ins["field"] = dict(struct=ty[8:], path=path, offset_bits=bits, via="type")



def parse_types(text):
    return [(k[1:], v) for k, v in _module(text)["types"].items()]


class DataLayout:
    """Fixed-size LLVM allocation layouts, in bits, scoped to one module."""

    def __init__(self, text, types):
        self.types = types
        self.cache = {}
        # LLVM DataLayout defaults, before the module's ABI overrides.
        self.integers = {1: 8, 8: 8, 16: 16, 32: 32, 64: 32}
        self.floats = {16: 16, 32: 32, 64: 64, 128: 128}
        self.pointers = {0: (64, 64)}
        self.non_integral = set()
        self.indexes = {0: 64}
        self.aggregate = 8
        # LLVM's default alloca address space is zero until an `A` component
        # names another one.
        self.alloc_space = 0
        data = text if isinstance(text, dict) else _module(text)
        spec = data["layout"]
        self.cache.update({k: {a: v for a, v in row.items() if a != "ref"}
                           for row in data.get("layouts", []) for k in [row["ref"]]})
        self.declared = spec is not None
        self.available = isinstance(spec, str)
        self.pointer_specs_known = spec is not False
        parts = spec.split("-") if self.available else []
        self.little_endian = "e" in parts
        for part in parts:
            key, *values = part.split(":")
            kind, num = key[:1], key[1:]
            if all(v.isdigit() for v in values):
                if kind == "p" and (not num or num.isdigit()) and 2 <= len(values) <= 4:
                    space = int(num or 0)
                    self.pointers[space] = int(values[0]), int(values[1])
                    self.indexes[space] = int(values[3] if len(values) == 4 else values[0])
                    continue
                if kind in ("i", "f") and num.isdigit() and values:
                    (self.integers if kind == "i" else self.floats)[int(num)] = int(values[0])
                    continue
                if key == "a" and values:
                    self.aggregate = max(8, int(values[0]))
                    continue
                if kind == "A" and num.isdigit():
                    self.alloc_space = int(num)
                    continue
            if part.startswith("ni:"):
                self.non_integral.update(int(n) for n in part.split(":")[1:])
            elif part.startswith(("p", "i", "f", "a", "A")):
                self.available = False
                if part.startswith("p"):
                    self.pointer_specs_known = False

    def word_gep(self, space):
        """Address arithmetic in `space` uses 64-bit pointers and indices."""
        return (self.pointer_specs_known
                and self.pointers.get(space, self.pointers[0])[0] == 64
                and self.indexes.get(space, self.indexes[0]) == 64)

    def layout(self, ty):
        if not self.available:
            return None
        if ty in self.cache:
            return self.cache[ty]
        # Iterative over the type graph so a deep chain of named records or
        # arrays does not hit the interpreter's recursion limit. A pending
        # type is marked `None`, so a cycle embedded by value stays
        # unresolved as before.
        stack = [(ty, "enter")]
        while stack:
            cur, stage, *rest = stack.pop()
            if stage == "enter":
                if cur in self.cache:
                    continue
                self.cache[cur] = None
                body = self.types.get(cur, cur)
                if m := _array(body):
                    stack.append((cur, "array", int(m[1]), m[2]))
                    stack.append((m[2], "enter"))
                elif (body.startswith("<{") and body.endswith("}>")
                      or body.startswith("{") and body.endswith("}")):
                    packed = body.startswith("<{")
                    inner = (body[2:-2] if packed else body[1:-1]).strip()
                    slots = [item.strip() for item in split_top(inner)] if inner else []
                    stack.append((cur, "record", packed, slots))
                    for slot in reversed(slots):
                        stack.append((slot, "enter"))
                else:
                    self.cache[cur] = self.scalar(body)
            elif stage == "array":
                count, elem = rest
                child = self.cache.get(elem)
                self.cache[cur] = (
                    dict(size_bits=count * child["size_bits"], align_bits=child["align_bits"])
                    if child else None)
            else:
                packed, slots = rest
                end, align = 0, 8 if packed else self.aggregate
                fields = []
                for slot in slots:
                    child = self.cache.get(slot)
                    if not child:
                        fields = None
                        break
                    if not packed:
                        align = max(align, child["align_bits"])
                        end = (end + child["align_bits"] - 1) // child["align_bits"] * child["align_bits"]
                    fields.append(dict(type_ref=slot, offset_bits=end, size_bits=child["size_bits"]))
                    end += child["size_bits"]
                if fields is None:
                    self.cache[cur] = None
                else:
                    self.cache[cur] = dict(
                        size_bits=(end + align - 1) // align * align, align_bits=align,
                        members=fields, packed=packed)
        return self.cache[ty]

    def scalar(self, ty):
        if _integer(ty):
            size = int(ty[1:])
            width = min((k for k in self.integers if k >= size), default=max(self.integers))
            align = self.integers[width]
        elif m := _ptr(ty):
            size, align = self.pointers.get(int(m[1] or 0), self.pointers[0])
        else:
            size = {"half": 16, "bfloat": 16, "float": 32, "double": 64,
                    "x86_fp80": 80, "fp128": 128, "ppc_fp128": 128}.get(ty)
            align = self.floats.get(size)
        if not size or not align or align < 8 or align & (align - 1):
            return None
        return dict(size_bits=(size + align - 1) // align * align, align_bits=align)

    def walk(self, ty, steps):
        """Follow one type path. Return `(stride, outer, inner, root)` in bits:
        the stride of the only register index, or None if all are constants;
        the constant part of the first index; the constant displacement inside
        the source element; and the size of that element. Struct members take
        constant indices. A register index on an array is not bounded."""
        if (not steps or self.indexes[0] != 64 or self.pointers[0][0] != 64
                or 0 in self.non_integral):
            return None
        root = self.layout(ty)
        if not root:
            return None
        stride, outer, inner = None, 0, 0
        for position, (index_ty, index) in enumerate(steps):
            if not _integer(index_ty):
                return None
            variable = index.startswith("%")
            if variable:
                if stride is not None or int(index_ty[1:]) > 64:
                    return None
                idx = None
            elif index.isdigit() and int(index).bit_length() < min(64, int(index_ty[1:])):
                idx = int(index)
            else:
                return None
            if not position:
                if variable:
                    stride = root["size_bits"]
                else:
                    outer = idx * root["size_bits"]
                continue
            layout = self.layout(ty)
            if not layout:
                return None
            if "members" in layout:
                if variable or index_ty != "i32" or idx >= len(layout["members"]):
                    return None
                field = layout["members"][idx]
                inner += field["offset_bits"]
                ty = field["type_ref"]
            elif m := _array(self.types.get(ty, ty)):
                ty = m[2]
                if variable:
                    stride = self.layout(ty)["size_bits"]
                elif idx < int(m[1]):
                    inner += idx * self.layout(ty)["size_bits"]
                else:
                    return None
            else:
                return None
        return stride, outer, inner, root["size_bits"]

    def fixed_gep(self, ty, steps):
        """Fold a constant aggregate path, including the outer allocation stride."""
        if not (path := self.walk(ty, steps)):
            return None
        stride, outer, inner, size = path
        total = outer + inner
        if stride is None and total % 8 == 0 and inner < size and total // 8 < 2**63:
            return total // 8
        return None

    def indexed_gep(self, ty, steps):
        """Split a path with one register index into `(stride, offset)` bytes.
        The address is `base + index * stride + offset`."""
        if not (path := self.walk(ty, steps)):
            return None
        stride, outer, inner, _ = path
        offset = outer + inner
        if (stride is None or stride % 8 or offset % 8
                or stride // 8 >= 2**63 or offset // 8 >= 2**63):
            return None
        return stride // 8, offset // 8


def iter_layouts(text):
    """Keep LLVM allocation slots distinct from source-level DWARF members."""
    types = {"%" + name: body for name, body in parse_types(text)}
    abi = DataLayout(text, types)
    for ref, body in types.items():
        yield dict(format="llvm", ref=ref, body=body, **(abi.layout(ref) or {}))
    debug = DebugFields(_module(text))
    for ref, node in debug.nodes.items():
        if node["kind"] not in ("DICompositeType", "DIDerivedType", "DIBasicType"):
            continue
        record = dict(format="dwarf", ref=ref, kind=node["kind"])
        for key in ("name", "tag", "baseType", "encoding", "flags", "dwarfAddressSpace"):
            if key in node:
                record[key] = node[key]
        for key, out in (("size", "size_bits"), ("align", "align_bits")):
            if node.get(key, "").isdigit():
                record[out] = int(node[key])
        if node.get("tag") == "DW_TAG_structure_type":
            # Preserve each member's type reference, including qualified,
            # pointer and array types. Bit fields retain their metadata flags.
            record["members"] = [
                dict(name=field.get("name"), offset_bits=offset,
                     type_ref=field.get("baseType"), flags=field.get("flags"),
                     **({"size_bits": size} if "size" in field else {}))
                for offset, size, field in debug.members(ref)]
            elements = debug.elements.get(node.get("elements"))
            record["complete"] = (
                elements is not None and "size_bits" in record
                and len(record["members"]) == len([r for r in elements.split(",") if r.strip()])
                and all("size_bits" in field for field in record["members"])
                and "DIFlagFwdDecl" not in node.get("flags", ""))
        if node.get("tag") == "DW_TAG_array_type":
            ranges = debug.elements.get(node.get("elements"))
            record["counts"] = (None if ranges is None else
                                [debug.counts.get(ref.strip()) for ref in ranges.split(",")])
        yield record


def _normalize(ins, asm_rules=None):
    for key in ("cases", "incoming", "steps"):
        if key in ins:
            ins[key] = list(map(tuple, ins[key]))
    for key in ("callees", "checked"):
        if key in ins:
            ins[key] = tuple(ins[key])
    if "site" in ins:
        site = ins["site"]
        site["kind"] = asm_kind(site)
        if asm_rules:
            site["kind"] = selected_kind(asm_selector(site), asm_rules)
    return ins


def parse_one_insn(text, triple="", *, abi=None):
    if not text.strip() or text.lstrip().startswith(("#", ";")) or DEBUG_CALL.match(text.strip()):
        return None
    return _normalize(_read("-", text.encode(), "--instruction", triple))


def parse_fn_body(lines, triple="", callees=None, *, abi=None, first_slot=0):
    text = f'target triple = "{triple}"\ndefine void @snippet() {{\n' + "\n".join(lines) + "\n}\n"
    return parse_ll(text)[0]["blocks"]


def repeated_returns(text):
    if "returns_twice" not in text:
        return None
    data = _module(text)
    single = set(data["single"])
    return lambda fn: ("returns_twice" in fn.get("attributes", "") or
                       "returns_twice" in fn["header"] or any("returns_twice" in s for s in fn["body"]) or
                       any(i.get("returns_twice") or i["op"] == "call" and i.get("callee") not in single
                           for _, _, i in instructions(fn)))


def _functions(data, asm_rules, expand_addresses):
    from copy import deepcopy
    module_types = data["types"]
    abi = DataLayout(data, module_types)
    debug = DebugFields(data) if data["nodes"] else None
    widths = {space: size for space, (size, _) in abi.pointers.items()} if abi.available else {}
    widths.update(dict.fromkeys(abi.non_integral))
    constrained = {global_name(k): v for k, v in data.get("constrained", {}).items()}
    for original in data["functions"]:
        fn = deepcopy(original)
        blocks = [(label, body) for label, body in fn["blocks"]]
        fn["blocks"] = blocks
        fn["pointer_widths"] = widths
        for _, _, ins in instructions(fn):
            _normalize(ins, asm_rules)
            if expand_addresses and ins["op"] == "store" and _integer(ins.get("ty", "")):
                if (v := ins["value"]).startswith("-") and _decimal(v):
                    bits = int(ins["ty"][1:])
                    if bits <= 64:
                        ins["raw"] = ins["raw"].replace(f" {v},", f" {int(v) % (1 << bits)},", 1)
            if ins.get("callee") in constrained and ins["callee"].startswith("llvm."):
                ins.setdefault("call_ranges", []).append(constrained[ins["callee"]])
            if decl := data.get("declarations", {}).get(ins.get("callee")):
                if found := decl.get("ret_promises"):
                    ins.setdefault("ret_promises", []).extend(found)
            if ins["op"] == "alloca" and "ty" in ins:
                source = ins["ty"]
                ins["ty"] = resolve_alloca_ty(source, module_types)
                if not alloca_extent_agrees(source, ins["ty"], module_types, abi):
                    ins["unsupported_alloca_layout"] = True
                # The module's allocation address space decides where
                # an omitted operand allocates. Equal pointer widths
                # and element strides do not give a nonzero space
                # ordinary stack semantics; refuse every allocation
                # there, including an explicit `addrspace(0)`.
                if abi.alloc_space != 0:
                    ins.setdefault("unsupported_alloca_form",
                                   f"allocation space {abi.alloc_space}")
            if ins["op"] == "gep" and not abi.word_gep(ins.get("addrspace", 0)):
                ins["unsupported_index_width"] = True
            if (ins["op"] == "gep" and ins.get("addrspace")
                    and (not abi.available or ins["addrspace"] in abi.non_integral)):
                # A nonzero, non-integral address space has no
                # checked word model: pointer offsets need not
                # be byte offsets. The scalar and aggregate
                # paths below must not emit a plain `Instr.gep`.
                ins["unsupported_addrspace"] = True
            if ins["op"] == "gep" and ins["elem"].startswith(("%", "{", "<", "[")):
                if ins.get("addrspace"):
                    ins["byte_offset"] = None
                    continue
                ins["byte_offset"] = abi.fixed_gep(ins["elem"], ins["steps"])
                if (ins["byte_offset"] is None
                        and (path := abi.indexed_gep(ins["elem"], ins["steps"]))):
                    if len(ins["steps"]) == 1:
                        ins["stride_bytes"] = path[0]
                    else:
                        ins["indexed"] = list(path)
            if ins["op"] == "icmp" and (ptr := _ptr(ins["ty"])):
                space = int(ptr[1] or 0)
                if not integral_pointer(abi, space):
                    ins["unsupported_ptr_layout"] = True
            if ins["op"] in ("ptrtoint", "inttoptr") and abi.available:
                ptr, integer = ((ins["from"], ins["to"]) if ins["op"] == "ptrtoint"
                                else (ins["to"], ins["from"]))
                if (ptr == "ptr" and abi.pointers[0][0] == 64 and 0 not in abi.non_integral
                        and _integer(integer) and int(integer[1:]) <= 64):
                    ins["pointer_bits"] = 64
        fn["entry_slot"] = normalize_blocks(blocks)
        if debug:
            debug.annotate(fn, blocks)
        fn.pop("bindings")
        fn.pop("locations")
        fn.pop("parameters", None)
        yield fn


def iter_functions(text, *, asm_rules=None, expand_addresses=False):
    data = _read("-", text.encode(), "--source", "--expand") if expand_addresses else _module(text)
    return _functions(data, asm_rules, expand_addresses)


def parse_module_text(text, *, asm_rules=None):
    return list(_functions(_read("-", text.encode(), "--fragments"), asm_rules, False))


def parse_ll(text, *, asm_rules=None):
    return list(iter_functions(text, asm_rules=asm_rules))


def extract_file(path, *, asm_rules=None):
    return list(_functions(_read(path, None, "--fragments"), asm_rules, False))


def canon_fn(fn):
    """Stable canonical text of a function's SSA body for hashing.

    Operands keep their LLVM names: numbering them by first use would give
    `ret %a` and `ret %b` the same text. The first line binds the parameters
    by position.
    """
    out = [json.dumps([fn.get("ptypes", []), fn.get("pnames", [])])]
    if "ret_promises" in fn:
        out.append(json.dumps(fn["ret_promises"]))
    for lbl, insns in fn["blocks"]:
        out.append(f"{lbl}:")
        for ins in insns:
            if ins is None:
                continue
            out.append(canon_insn(ins))
    return "\n".join(out)


def canon_insn(ins):
    op = ins.get("op")
    if op == "alloca" and "ty" in ins:
        # Type and count are part of the canonical form: `alloca i32, i64 0`
        # and `alloca i8, i64 64` allocate different storage.
        return (f"{ins['result']} = alloca {ins.get('ty')}"
                + (f", {ins.get('count_ty', 'i64')} {ins.get('count')}"
                   if ins.get("count") else "")
                + (f", align {ins['align']}" if ins.get("align") else "")
                + (", unsupported layout" if ins.get("unsupported_alloca_layout") else "")
                + (f", unsupported form {ins['unsupported_alloca_form']}"
                   if ins.get("unsupported_alloca_form") else ""))
    if ("pointer_bits" in ins or "stride_bytes" in ins or "indexed" in ins or "site" in ins or ins.get("indirect") or "checked" in ins
            or "call_ranges" in ins or "ret_promises" in ins or "bundles" in ins or "unsupported_index_width" in ins or "unsupported_addrspace" in ins or (op in ("extractvalue", "insertvalue") and "idx" in ins)):
        return json.dumps(ins, sort_keys=True, separators=(",", ":"))
    if op == "extram" or "raw" in ins:
        if "targets" in ins:
            # An `indirectbr` the replay cannot follow still names the
            # address and every destination its fingerprint must record.
            return (f"{ins.get('result')} = indirectbr {ins['addr']} "
                    + "[" + ", ".join(f"label {t}" for t in ins["targets"]) + "]")
        if op not in ("load", "store"):
            return f"{ins.get('result')} = ?:{op}"
    if op in ("br",):
        return f"{ins['result']} = br {ins['target']}"
    if op == "cbr":
        return f"{ins['result']} = cbr {ins['cond']} {ins['t']} {ins['f']}"
    if op == "ret":
        if ins.get("v") is None:
            return f"{ins['result']} = ret void"
        ty = ins.get("ty")
        return f"{ins['result']} = ret {ty} {ins['v']}" if ty else f"{ins['result']} = ret {ins['v']}"
    if op == "unreachable":
        return "unreachable"
    if op == "switch":
        cs = ",".join(f"{c}->{t}" for c, t in ins["cases"])
        return f"switch {ins['ty']} {ins['v']} {ins['default']} [{cs}]"
    if op in ("binop", "add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "sdiv", "urem", "srem"):
        fl = ins.get("flags", {})
        fs = "".join(k for k in ("nsw", "nuw", "exact", "disjoint") if fl.get(k))
        return f"{ins['result']} = {op} {fs} {ins.get('ty')} {ins['lhs']} {ins['rhs']}"
    if op == "icmp":
        flag = "samesign " if ins.get("samesign") else ""
        return f"{ins['result']} = icmp {flag}{ins['pred']} {ins.get('ty')} {ins['lhs']} {ins['rhs']}"
    if op == "select":
        return f"{ins['result']} = select {ins.get('ty')} {ins['cond']} {ins['t']} {ins['f']}"
    if op == "gep":
        st = ",".join(f"{ty}:{v}" for ty, v in ins.get('steps', []))
        if "byte_offset" in ins:
            st += f" byte_offset={ins['byte_offset']}"
        return f"{ins['result']} = gep {ins.get('elem')} {ins['base']} {st}"
    if op == "phi":
        inc = ",".join(f"{v}:{l}" for v, l in ins.get("incoming", []))
        return f"{ins['result']} = phi {ins.get('ty')} [{inc}]"
    if op in ("call",):
        return f"{ins['result']} = call {ins.get('callee')}({','.join(ins.get('args', []))})"
    if op == "callbr":
        return f"{ins['result']} = callbr {ins.get('callee')} -> {ins['t']} {ins.get('other')}"
    if op in ("zext", "sext", "trunc", "bitcast", "inttoptr", "ptrtoint", "addrspacecast"):
        fs = "".join(k + " " for k in ("nsw", "nuw", "nneg") if ins.get("flags", {}).get(k))
        return f"{ins['result']} = {op} {fs}{ins.get('from')}->{ins.get('to')} {ins.get('v')}"
    if op == "freeze":
        return f"{ins['result']} = freeze {ins['ty']} {ins.get('v')}"
    if op in ("load", "store"):
        return f"{ins['result']} = {op} {ins.get('raw')}"
    if op in ("extractvalue", "insertvalue"):
        return f"{ins['result']} = {op} {ins.get('raw')}"
    return f"{ins.get('result')} = {op}"


def lean_str(x):
    if x is None:
        return "none"
    return "some " + json.dumps(str(x))


def lean_list(xs):
    return "[" + ", ".join(xs) + "]"


def lean_ty(x):
    if x is None:
        return "Ty.void"
    x = str(x).strip()
    if x == "ptr":
        return "Ty.ptr"
    if x == "void":
        return "Ty.void"
    if x.startswith("i") and x[1:].isdigit():
        return f"(Ty.i {x[1:]})"
    if x.startswith("{"):
        return "Ty.ptr"
    if x.startswith("["):
        return "Ty.ptr"
    if x.startswith("<"):
        return "Ty.ptr"
    return "Ty.ptr"


def lean_alloca_ty(x):
    """Lean `Ty` for an allocation element, or None when it cannot be sized.

    Integers and pointers size directly; arrays become `Ty.arr` and literal
    aggregates `Ty.agg`. Named types are expanded by `iter_functions`, so a
    remaining `%…` (opaque, forward-declared or recursive) has no usable
    allocation. Vectors and float spellings fall back to `Ty.ptr` in
    `lean_ty` for loads/stores, but an allocation of them must not silently
    become one pointer element.

    Iterative: the resolved form of a deep named-type chain is a deeply
    nested string, and the recursive form overflowed the stack on it.
    """
    if not isinstance(x, str) or not x:
        return None
    stack = [("eval", x.strip())]
    results = []
    while stack:
        action = stack.pop()
        if action[0] == "array":
            inner = results.pop()
            results.append(f"(Ty.arr {int(action[1])} {inner})" if inner else None)
        elif action[0] == "record":
            parts = [results.pop() for _ in range(action[1])][::-1]
            results.append(f"(Ty.agg [{', '.join(parts)}])" if parts and all(parts) else None)
        else:
            payload = action[1]
            if payload == "ptr" or _integer(payload):
                results.append(lean_ty(payload))
            elif m := _array(payload):
                stack.append(("array", m[1]))
                stack.append(("eval", m[2]))
            elif payload.startswith("{") and payload.endswith("}"):
                fields = split_top(payload[1:-1]) if payload[1:-1].strip() else []
                stack.append(("record", len(fields)))
                for f in reversed(fields):
                    stack.append(("eval", f.strip()))
            else:
                results.append(None)
    return results[0]


# The fixed layout of `Solver.Llvm.allocSize`, written as an LLVM data layout.
MODELED_LAYOUT = 'target datalayout = "e-i64:64-i128:128"'


def alloca_extent_agrees(source, resolved, types, abi):
    """Whether the model gives an allocation element the module's stride.

    A declared layout that cannot be read gives no stride evidence, not even for
    byte-sized elements: every allocation is refused. Without any declared
    layout there is no source stride to compare, so named types nested in an
    array or record stay unresolved.
    """
    if lean_alloca_ty(resolved) is None:
        return True  # Already unresolved at emission.
    if not abi.available:
        return not abi.declared and not has_nested_name(source, types)
    actual = abi.layout(resolved)
    modeled = DataLayout(MODELED_LAYOUT, {}).layout(resolved)
    return bool(actual and modeled and actual["size_bits"] == modeled["size_bits"])


# LLVM names cannot spell this register, so reading it has no result.
UNSUPPORTED = '(Val.reg "<unsupported>")'


def lean_val(x, bits=64):
    if x is None:
        return "Val.undef"
    if isinstance(x, tuple):
        x = x[0]
    x = str(x).strip()
    if _register(x):
        return f"(Val.reg {json.dumps(x[1:])})"
    if x.startswith("@"):
        return f"(Val.glob {json.dumps(x[1:])})"
    if x.startswith("ptrtoint (ptr @") and x.removesuffix(")").endswith(" to i64"):
        name = x.removesuffix(")")[15:-7]
        if _symbol(name):
            return f"(Val.globAddr {json.dumps(name)})"
    if x in ("null", "zeroinitializer"):
        return "Val.null"
    if x == "undef":
        return "Val.undef"
    if x == "poison":
        return "Val.poison"
    if x in ("true", "false"):
        return f"(Val.int {bits} {1 if x == 'true' else 0})"
    # The word evaluator has no floating-point values.
    if x.startswith("0x") or ("." in x and x.lstrip("-")[:1].isdigit()):
        return UNSIZED
    if _decimal(x):
        # LLVM decimal literals are base ten even with a leading zero.
        # Strip leading zeros before conversion so a zero-padded
        # literal does not trip Python's digit-conversion limit. A
        # literal with more significant digits than the conversion
        # limit folds digit by digit modulo this width's word
        # instead of aborting extraction: `evalScalar` masks a
        # `Val.int` with `mask bits`, so folding at any other width
        # would drop bits the semantics keeps.
        token = x
        sign = "-" if token.startswith("-") else ""
        digits = token.lstrip("+-").lstrip("0") or "0"
        if len(digits) > 4300:
            modulus = 1 << int(bits)
            value = 0
            for digit in digits:
                value = (value * 10 + int(digit)) % modulus
            if sign:
                value = (-value) % modulus
            return f"(Val.int {bits} ({value}))"
        return f"(Val.int {bits} ({int(sign + digits, 10)}))"
    # Metadata arguments annotate a call and carry no run-time value.
    if x.startswith("metadata "):
        return "Val.undef"
    # Val.undef evaluates to zero, which an unread expression need not equal.
    return UNSUPPORTED


def iw(ty, default=64):
    ty = str(ty or "").strip()
    if ty.startswith("i") and ty[1:].isdigit():
        return ty[1:]
    return str(default)


def icmp_operands(ins):
    """Return scalar operands as read by the evaluator, or reject the comparison."""
    ty = ins["ty"]
    if _integer(ty):
        return ins["lhs"], ins["rhs"]
    if not _ptr(ty) or ins.get("unsupported_ptr_layout"):
        return None
    values = tuple(pointer_operand(ty, ins[key]) for key in ("lhs", "rhs"))
    return None if None in values else values


def instructions(fn):
    for block, insns in fn["blocks"]:
        for index, ins in enumerate(insns):
            yield block, index, ins


def asm_sites(fn):
    for block, index, ins in instructions(fn):
        if "site" in ins:
            op = ins.get("call_op", ins["op"])
            successors = [ins["t"], *ins["other"]] if op == "callbr" else []
            yield {"block": block, "index": index, "result": ins["result"],
                   "successors": successors, **ins["site"]}


def lean_site(site):
    fields = [f"{key} := {json.dumps(value)}" for key, value in site.items()
              if key not in ("kind", "result")]
    fields.append(f"kind := .{site['kind']}")
    fields.append(f"result := {lean_str(site['result'])}")
    return "{ " + ", ".join(fields) + " }"


def lean_arg(value, ty):
    """A call argument. The evaluator reads all 64 bits of a literal, so a
    negative one is written as the word of its declared width."""
    bits = int(iw(ty))
    if bits <= 64 and _decimal(value):
        value = str(int(value) % (1 << bits))
    return lean_val(value, bits)


def asm_return(site):
    """The return type of an inline-assembly call. It is `void` exactly when
    the call has no output, whether or not a result name is written."""
    return strip_attrs(site["signature"])


def lean_asm_call(ins):
    site = ins["site"]
    args = [lean_arg(value, read_ty(operand, 0)[0])
            for value, operand in zip(ins["args"], site["operands"])]
    ty = asm_return(site)
    if ty.startswith("{") and ty.endswith("}"):
        ret = "some (Ty.agg " + lean_list(lean_ty(t) for t in split_top(ty[1:-1])) + ")"
    else:
        ret = "none" if ty == "void" else "some " + lean_ty(ty)
    return (f"{{ callee := Callee.asm {json.dumps(site['text'])} "
            f"{str(ins['sideeffect']).lower()}, args := {lean_list(args)}, ret := {ret} }}")


def assumption(ins):
    """A direct `llvm.assume` call."""
    return not ins["indirect"] and ins.get("callee") == "llvm.assume"


def mistyped_memory_call(ins):
    """A byte-modeled memory intrinsic whose declared operand types differ
    from its overload. The emitted operands no longer carry a register's
    type, so this is the last place to see them. The evaluator itself
    rejects a wrong argument count."""
    name, _, width = (ins.get("callee") or "").rpartition(".")
    if (width not in ("i32", "i64") or len(ins["arg_tys"]) != 4 or name not in
            ("llvm.memset.p0", "llvm.memset.inline.p0", "llvm.memcpy.p0.p0",
             "llvm.memcpy.inline.p0.p0", "llvm.memmove.p0.p0")):
        return False
    types = ["ptr" if ty == "ptr addrspace(0)" else ty for ty in ins["arg_tys"]]
    return types != ["ptr", "i8" if name.startswith("llvm.memset.") else "ptr", width, "i1"]


def lean_call(ins):
    if ins["indirect"]:
        callee = f"Callee.indirect {lean_val(ins['operand'])}"
    else:
        callee = f"Callee.fn {json.dumps(ins['callee'])}"
    args = lean_list(map(lean_arg, ins["args"], ins["arg_tys"]))
    # Void, pointer and aggregate returns keep the one-word default.
    ret = "none" if ins["op"] == "callbr" else "some " + lean_ty(ins.get("ret_ty", "i64"))
    return f"{{ callee := {callee}, args := {args}, ret := {ret} }}"



def _memory_body(raw):
    body = raw.partition(" ")[2].strip()
    while body.startswith(("atomic ", "volatile ")):
        body = body.partition(" ")[2].strip()
    return body


def _sized(t):
    return t == "ptr" or _integer(t)


def memory_operands(raw):
    """Compatibility view for consumers which pass a printed load or store."""
    parts = [s.strip() for s in split_top(_memory_body(raw))]
    if len(parts) < 2 or parts[1][:3] != "ptr" or not parts[1][3:4].isspace() or not (address := parts[1][3:].strip()):
        return None
    ordered = False
    for _ in range(2):
        suffix = address.rsplit(None, 1)
        if len(suffix) != 2:
            break
        if suffix[1] in ("unordered", "monotonic", "acquire", "release", "seq_cst"):
            ordered = True
        elif not suffix[1].startswith("syncscope("):
            break
        address = suffix[0]
    if raw.startswith("load"):
        return parts[0], None, address
    if ordered:
        return None
    ty, end = read_ty(parts[0], 0)
    return ty, parts[0][end:].strip(), address


def lanewise(ins):
    """True when the operation computes one value per vector lane."""
    if ins.get("vector"):
        return True
    key = {"zext": "from", "sext": "from", "trunc": "from",
           "ptrtoint": "from", "inttoptr": "from"}.get(ins.get("op"), "ty")
    return (ins.get("op") in ("add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr",
                              "udiv", "sdiv", "urem", "srem", "zext", "sext", "trunc",
                              "ptrtoint", "inttoptr")
            and str(ins.get(key, "")).startswith("<"))


# No emitted instruction defines this register, so reading it has no result.
UNSIZED = '(Val.reg "<unsized>")'


# The same for a lane-wise operation.
VECTOR = '(Val.reg "<vector>")'


def unresolved(definition):
    """True when an emitted function reads an operand the lowering left open.

    The model faults there while LLVM may continue, so a bound on the model's
    steps says nothing about the function. A call that leaves the function
    resumes whatever its operands are, so those are not read.
    """
    head, *calls = definition.split("{ callee := Callee.")
    text = head + "".join(call if call.startswith('fn "llvm.') else call.partition(", ret := ")[2]
                          for call in calls)
    return any(marker in text for marker in (UNSUPPORTED, UNSIZED, VECTOR))


def open_operand(definition):
    """True when a body holds an operand that only the step sweep admits.

    Consumers whose checkers do not cover constant global addresses yet
    refuse them together with unsupported operands.
    """
    return UNSUPPORTED in definition or "(Val.globAddr " in definition



def has_extram(definition):
    for i, char, _ in _positions(definition):
        if char == "I" and definition.startswith("Instr.extram", i):
            if (not i or definition[i-1] in " \t\n([{,=") and definition[i+12:i+13].isspace():
                return True
    return False


def emit_insn(ins, entry_slot=None):
    r = ins.get("result")
    res = "some " + json.dumps(r[1:]) if r and r.startswith("%") else "none"
    op = ins.get("op")
    if lanewise(ins):
        # The evaluator holds one word per register. No emitted instruction
        # defines this operand, so the operation has no result.
        body = f"Instr.freeze (Ty.i 1) {VECTOR}"
    elif op in ("add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "sdiv", "urem", "srem"):
        fl = ins.get("flags", {})
        w = iw(ins.get("ty"), 32)
        f = (f"{{ nsw := {str(fl.get('nsw', False)).lower()}, "
             f"nuw := {str(fl.get('nuw', False)).lower()}, "
             f"exact := {str(fl.get('exact', False)).lower()}"
             + (", disjoint := true" if fl.get("disjoint") else "") + " }")
        body = f"Instr.binop (BinOp.{op}) {f} {w} {lean_val(ins.get('lhs'), w)} {lean_val(ins.get('rhs'), w)}"
    elif op == "icmp":
        operands = icmp_operands(ins)
        # The sign of a packed pointer word is not the sign of its address.
        if operands is None or ins.get("samesign") and _ptr(ins["ty"]):
            body = 'Instr.extram "unsupported comparison" 0 Val.poison Val.poison'
        else:
            w = iw(ins["ty"])
            ty = "IcmpType.ptr" if _ptr(ins["ty"]) else w
            lhs, rhs = (lean_val(v, w) for v in operands)
            ctor = "icmpSameSign" if ins.get("samesign") else "icmp"
            body = f"Instr.{ctor} (IcmpPred.{ins['pred']}) {ty} {lhs} {rhs}"
    elif op == "select":
        body = (f"Instr.select {lean_val(ins.get('cond'), 1)} "
                f"{lean_ty(ins.get('ty'))} {lean_val(ins.get('t'))} {lean_val(ins.get('f'))}")
    elif op in ("zext", "sext", "trunc"):
        body = (f"Instr.{op} {iw(ins.get('from'), 32)} {iw(ins.get('to'), 32)} "
                f"{lean_val(ins.get('v'), iw(ins.get('from'), 32))}")
        if op == "zext" and ins.get("flags", {}).get("nneg"):
            body += " true"
        if op == "trunc" and ins.get("flags"):
            flags = ", ".join(f"{k} := true" for k in ("nsw", "nuw") if ins["flags"].get(k))
            body += f" {{ {flags} }}"
    elif op in ("load", "store") and not _sized(read_ty(_memory_body(ins.get("raw", "")), 0)[0]):
        body = (f"Instr.load (Ty.i 8) {UNSIZED} 0" if op == "load"
                else f"Instr.store (Ty.i 8) {UNSIZED} {UNSIZED} 0")
    elif ins.get("unsupported_index_width"):
        # A narrower index wraps inside the low bits of the address; the word
        # evaluator would carry into the high bits. No receipt may read this.
        body = f'Instr.extram "unsupported index width" 0 {UNSUPPORTED} Val.poison'
    elif ins.get("unsupported_addrspace"):
        # A nonzero, non-integral address space has no checked word model;
        # the base keeps its own register but no receipt may read this.
        body = f'Instr.extram "unsupported address space" 0 {UNSUPPORTED} Val.poison'
    elif (op == "gep" and not {"byte_offset", "stride_bytes"} & ins.keys()
          and not _sized(ins.get("elem", ""))):
        body = f"Instr.gep (Ty.i 8) {UNSIZED} []"
    elif op == "ptrtoint" and "pointer_bits" in ins:
        # Only a flat word has an integer address; `zext` would keep the
        # low bits of a block-tagged pointer instead.
        body = f"Instr.ptrtoint {iw(ins.get('to'), 64)} {lean_val(ins['v'], 64)}"
    elif "pointer_bits" in ins:
        # The scalar evaluator represents integral pointers as packed words.
        src, dst = (int(iw(ins[k], ins["pointer_bits"])) for k in ("from", "to"))
        cast = "trunc" if src > dst else "zext"
        body = f"Instr.{cast} {src} {dst} {lean_val(ins['v'], src)}"
    elif op == "gep" and "stride_bytes" in ins:
        ty, idx = ins["steps"][0]
        body = (f"Instr.gep (Ty.arr {ins['stride_bytes']} (Ty.i 8)) {lean_val(ins['base'])} "
                f"[{{ ty := {lean_ty(ty)}, value := {lean_val(idx, iw(ty))} }}]")
    elif op == "gep" and "byte_offset" in ins:
        # An unresolved aggregate is not a pointer-sized stride.
        offset = ins["byte_offset"]
        if offset is None and "indexed" in ins:
            # A byte-array source element scales the register index by the
            # stride. The second index then adds the constant displacement.
            stride, offset = ins["indexed"]
            ty, idx = next(step for step in ins["steps"] if step[1].startswith("%"))
            body = (f"Instr.gep (Ty.arr {stride} (Ty.i 8)) {lean_val(ins['base'])} "
                    f"[{{ ty := {lean_ty(ty)}, value := {lean_val(idx, iw(ty))} }}, "
                    f"{{ ty := Ty.i 64, value := Val.int 64 {offset} }}]")
        elif offset is None:
            body = 'Instr.extram "unresolved aggregate" 0 Val.undef Val.undef'
        else:
            body = (f"Instr.gep (Ty.i 8) {lean_val(ins['base'])} "
                    f"[{{ ty := Ty.i 64, value := Val.int 64 {offset} }}]")
    elif op == "gep":
        steps = []
        for ty, v in ins.get("steps", []):
            steps.append(f"{{ ty := {lean_ty(ty)}, value := {lean_val(v, iw(ty, 64))} }}")
        body = (f"Instr.gep {lean_ty(ins.get('elem'))} {lean_val(ins.get('base'))} "
                f"[{', '.join(steps)}]")
    elif op == "load":
        operands = memory_operands(ins.get("raw", ""))
        # An unparsed load has no established width or address, so inventing
        # an 8-byte `undef` load would model a different access. The
        # extractor's parser accepts spellings `llvm-as` rejects (a bare
        # `ptr`, `nontemporal`), so the unparsed case is reachable.
        if operands is None or lean_val(operands[2]) == UNSUPPORTED:
            body = 'Instr.extram "unparsed load" 0 Val.undef Val.undef'
        else:
            ty, _, ptr = operands
            body = f"Instr.load {lean_ty(ty)} {lean_val(ptr)} 0"
    elif op == "store":
        operands = memory_operands(ins.get("raw", ""))
        # Address and value `undef` give an unread store no result.
        if (operands is None or ins.get("unresolved_address") or not _stored(operands[1])
                or lean_val(operands[2]) == UNSUPPORTED):
            operands = "i64", "undef", "undef"
        ty, value, ptr = operands
        body = f"Instr.store {lean_ty(ty)} {lean_val(ptr)} {lean_val(value)} 0"
    elif op == "alloca":
        if ins.get("unsupported_alloca_form"):
            # A modifier, address space or tail the word model does not
            # represent changes where the block lives; refuse rather
            # than emit an ordinary stack allocation.
            body = 'Instr.extram "unsupported alloca form" 0 Val.undef Val.undef'
        elif (elem := lean_alloca_ty(ins.get("ty"))) is None or ins.get("unsupported_alloca_layout"):
            # Unresolved, opaque, recursive or vector element type: no usable
            # pointer, rather than a guessed 8-byte allocation.
            body = 'Instr.extram "unresolved alloca type" 0 Val.undef Val.undef'
        else:
            count = ins.get("count")
            width = ins.get("count_ty", "i64")
            bits = int(width[1:]) if _integer(width) else None
            if count is None:
                c = "none"
            elif bits and _decimal(count):
                n = int(count)
                c = f"(some (Val.int {bits} {n if n >= 0 else f'({n})'}))"
            elif bits and _register(count):
                c = f"(some {lean_val(count)})"
            else:
                body = 'Instr.extram "unresolved alloca count" 0 Val.undef Val.undef'
                c = None
            if c is not None:
                body = f"Instr.alloca {elem} {c}"
                if count is not None and bits != 64:
                    body += f" {bits}"
    elif op == "phi":
        incs = ", ".join(
            f"({lean_val(v)}, {json.dumps('entry' if lbl == entry_slot else lbl.lstrip('%'))})"
            for v, lbl in ins.get("incoming", []))
        body = f"Instr.phi {lean_ty(ins.get('ty'))} [{incs}]"
    elif op == "freeze":
        body = f"Instr.freeze {lean_ty(ins['ty'])} {lean_val(ins.get('v'), iw(ins['ty']))}"
    elif op == "call" and "checked" in ins:
        arithmetic, signed, bits = ins["checked"]
        x, y = (lean_val(a, bits) for a in ins["args"])
        body = f"Instr.checked .{arithmetic} {str(signed).lower()} {bits} {x} {y}"
    elif op == "extractvalue" and "idx" in ins:
        body = f"Instr.extractvalue {lean_val(ins['v'])} {ins['idx']}"
    elif op == "insertvalue" and "idx" in ins:
        body = f"Instr.insertvalue {lean_val(ins['v'])} {lean_val(ins.get('insert'))} {ins['idx']}"
    elif op in ("extractvalue", "insertvalue") and "member" in ins:
        # An operand that is not a register or global has no use to record.
        operands = [lean_val(v) if v.startswith(("%", "@")) else "Val.undef"
                    for v in ins["members"]]
        body = f"Instr.{op} {' '.join(operands)} {ins['member']}"
    elif op == "call" and assumption(ins):
        # Runs no code. Dropping the condition keeps every defined execution,
        # and a result-free step keeps statement positions.
        res, body = "none", "Instr.binop .add {} 32 (Val.int 32 0) (Val.int 32 0)"
    elif op == "call" and mistyped_memory_call(ins):
        # Not a call either: no summary or external response may continue it.
        body = 'Instr.extram "memory intrinsic signature" 0 Val.undef Val.undef'
    elif op == "call":
        body = "Instr.call " + lean_call(ins)
    elif op == "call_asm":
        body = "Instr.call " + lean_asm_call(ins)
    else:
        body = "Instr.extram \"other\" 0 Val.undef Val.undef"
    return f"{{ result := {res}, body := {body} }}"


tables = []
phi_marker = None


def emit_block(blk, fn):
    lbl, insns = blk
    terms = {"br", "cbr", "ret", "switch", "callbr", "unreachable"}
    stmts = []
    term = "Term.unreachable"
    for ins in insns:
        op = ins.get("op")
        if op in terms:
            if op == "br":
                term = f"Term.br {json.dumps(ins['target'].lstrip('%'))}"
            elif op == "cbr":
                term = (f"Term.cbr {lean_val(ins.get('cond'), 1)} "
                        f"{json.dumps(ins['t'].lstrip('%'))} {json.dumps(ins['f'].lstrip('%'))}")
            elif op == "ret":
                if ins.get("v"):
                    term = f"Term.ret (some ({lean_val(ins['v'])}))"
                else:
                    term = "Term.ret none"
            elif op == "switch":
                bits = int(ins["ty"][1:])
                selector = lean_val(ins["v"], bits)
                if bits < 64 and ins["v"].startswith("%"):
                    # The evaluator reads registers as words even for narrow
                    # phi inputs. Reserve a name outside the LLVM identifier
                    # alphabet and narrow immediately before dispatch.
                    tmp = json.dumps(f"#switch.{lbl}")
                    stmts.append(f"{{ result := some {tmp}, body := "
                                 f"Instr.trunc 64 {bits} {selector} }}")
                    selector = f"(Val.reg {tmp})"
                cs = ", ".join(
                    f"{{ value := {c}, target := {json.dumps(t.lstrip('%'))} }}"
                    for c, t in ins["cases"])
                term = (f"Term.switch {selector} "
                        f"{json.dumps(ins['default'].lstrip('%'))} [{cs}]")
            elif op == "callbr":
                t = ins["t"].lstrip("%")
                others = [label.lstrip("%") for label in ins.get("other") or []]
                call = lean_asm_call(ins) if "site" in ins else lean_call(ins)
                term = f"Term.callbr {call} {json.dumps(t)} {json.dumps(others)}"
            else:
                term = "Term.unreachable"
            continue
        stmts.append(emit_insn(ins, fn.get("entry_slot")))
    return (f"{{ label := {json.dumps(lbl)}, body := {lean_list(stmts)}, "
            f"term := {term} }}")


def lean_symbol(name):
    """Keep simple suffixes readable and reserve the escape prefix itself."""
    if name.isascii() and name.replace("_", "x").isalnum() and not name.startswith("encoded_"):
        return name
    return "encoded_" + name.encode().hex()


def emit_lean_fn(out, fn):
    """Emit the SSA function and its separately inspectable asm obligations."""
    blocks = ", ".join(emit_block(b, fn) for b in fn["blocks"])
    name = lean_symbol(fn["name"])
    ps = ", ".join(f"({json.dumps(pn[1:] if pn.startswith('%') else pn)}, {lean_ty(pt)})"
                   for pt, pn in zip(fn["ptypes"], fn["pnames"]))
    out.write(f"def fn_{name} : Fn := {{ name := {json.dumps(fn['name'])}, "
              f"params := [{ps}], ret := {lean_ty(fn.get('ret'))}, "
              f"blocks := [{blocks}] }}\n")
    sites = lean_list(lean_site(site) for site in asm_sites(fn))
    out.write(f"def asmSites_{name} : List EnvSpec.Asm.Site := {sites}\n")


# ---------------------------------------------------------------- driver


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--build-dir", required=True)
    ap.add_argument("--work-dir", default=None)
    ap.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 4))
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--ir-only", action="store_true", help="trust existing IR without recompiling")
    mode.add_argument("--emit-only", action="store_true", help="refresh IR and skip parsing")
    ap.add_argument("--ccache-dir", help="use a trusted local ccache directory for Clang replay")
    ap.add_argument("--json", default=None)
    ap.add_argument("--layout-jsonl", help="stream module-local LLVM and DWARF type layouts")
    ap.add_argument("--asm-jsonl", help="stream all inline assembly sites, including unknowns")
    ap.add_argument("--pack", help="read target conventions and assembly bindings from a TOML pack")
    ap.add_argument("--emit-lean", default=None)
    ap.add_argument("--module-name", default="Extracted")
    ap.add_argument("--limit", type=int, default=0)
    args = ap.parse_args()

    if args.emit_only and (args.json or args.asm_jsonl or args.layout_jsonl or args.emit_lean or args.pack):
        ap.error("--emit-only cannot produce parsed outputs or apply a pack")
    asm_rules = None
    target = {}
    if args.pack:
        try:
            data = read_pack(args.pack)
            target = data.get("target", {})
            asm_rules = asm_global_rules(data["asm_globals"]) if "asm_globals" in data else {}
        except (OSError, ValueError) as err:
            ap.error(f"--pack: {err}")
    if args.ir_only and args.ccache_dir:
        ap.error("--ir-only does not invoke the compiler")
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    build_dir = os.path.abspath(args.build_dir)
    cc_path = os.path.join(build_dir, "compile_commands.json")
    with open(cc_path) as db:
        cc = json.load(db)
    if args.limit:
        cc = cc[: args.limit]
    work = os.path.abspath(args.work_dir or os.path.join(build_dir, ".klean_ll"))
    os.makedirs(work, exist_ok=True)

    t0 = time.time()
    units = {}
    for e in cc:
        if e["file"].endswith((".s", ".S")):
            continue
        if not args.ir_only and not e.get("arguments", e.get("command")):
            ap.error(f"missing compile command for {e['file']} (use --ir-only for snapshots)")
        out = ll_path(work, e)
        if out in units:
            ap.error(f"nonunique IR path for {units[out]['file']} and {e['file']}")
        units[out] = e

    emit_fail = []
    if args.ir_only:
        for path, e in units.items():
            if not os.path.isfile(path) or not os.path.getsize(path):
                emit_fail.append((e["file"], f"missing or empty IR: {path}"))
    else:
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
            futs = {}
            for out, e in units.items():
                directory = os.path.join(build_dir, e.get("directory", ""))
                command = e.get("arguments", e.get("command"))
                futs[ex.submit(emit_ll, command, directory, out, args.ccache_dir)] = out
            for f in concurrent.futures.as_completed(futs):
                rc, err = f.result()
                if rc != 0:
                    out = futs[f]
                    # A failed refresh must not leave an older cache entry
                    # available to consumers of this compilation database.
                    with contextlib.suppress(FileNotFoundError):
                        os.unlink(out)
                    emit_fail.append((units[out]["file"], err))
    emit_time = time.time() - t0
    if emit_fail:
        print(f"emit failures: {len(emit_fail)}", file=sys.stderr)
        for f, err in emit_fail[:5]:
            print(" ", f, err, file=sys.stderr)
        return 1
    if args.emit_only:
        print(f"TUs={len(units)} emit={emit_time:.1f}s")
        return 0

    with contextlib.ExitStack() as outputs:
        layouts = outputs.enter_context(open(args.layout_jsonl, "w")) if args.layout_jsonl else None
        sites = outputs.enter_context(open(args.asm_jsonl, "w")) if args.asm_jsonl else None
        lean = outputs.enter_context(open(args.emit_lean, "w")) if args.emit_lean else None
        if lean:
            lean.write("import Klean.Llvm.Semantics\nimport EnvSpec.Asm\nopen Klean.Llvm\n\n"
                       f"namespace {args.module_name}\n\n")
        status = summarize(cc, work, emit_time, args.json, sites, lean, asm_rules, target, layouts)
        if emit_fail:
            status = 1
        if lean:
            lean.write(f"\nend {args.module_name}\n")
        return status


def summarize(cc, work, emit_time, report_path, sites, lean, asm_rules=None, target=None, layouts=None):
    """Stream site records and Lean definitions as each unit is parsed."""
    t1 = time.time()
    total_fns = 0
    gep_fields = []
    decl_tags = {}
    parsed_fns = 0
    ops = Counter()
    all_calls = []
    hashes = {}
    asm_kinds = Counter()
    atomic_count = 0
    tus_parsed = 0
    units = [e for e in cc if not e["file"].endswith((".s", ".S"))]
    for e in units:
        p = ll_path(work, e)
        source = e["file"]
        if lean and len(units) > 1:
            namespace = "Unit_" + source.encode().hex()
            lean.write(f"namespace {namespace}\n")
        tus_parsed += 1
        with open(p, errors="replace") as ir:
            text = ir.read()
        if layouts:
            for record in iter_layouts(text):
                print(json.dumps(dict(source=source, **record)), file=layouts)
        functions = iter_functions(text, asm_rules=asm_rules)
        del text
        for fn in functions:
            if not fn["name"]:
                raise ValueError(f"unrecognized definition in {source}: {fn['header']}")
            key = quote(fn["name"], safe="$") + "@" + source
            if key in hashes:
                raise ValueError(f"duplicate function {fn['name']} in {source}")
            if fn["btf_decl_tags"]:
                decl_tags[key] = fn["btf_decl_tags"]
            hashes[key] = hashlib.sha1(canon_fn(fn).encode()).hexdigest()[:16]
            total_fns += 1
            if lean:
                emit_lean_fn(lean, fn)
            for site in asm_sites(fn):
                asm_kinds[site["kind"]] += 1
                if sites:
                    record = {"source": e["file"], "function": fn["name"], **site}
                    print(json.dumps(record), file=sites)
            if not fn["blocks"]:
                ops["unparsed"] += 1
                continue
            bad = False
            for block, index, ins in instructions(fn):
                op = ins.get("op", "?")
                ops[op] += 1
                if report_path and "field" in ins:
                    gep_fields.append({"source": e["file"], "function": fn["name"],
                                       "result": ins["result"], "base": ins["base"], **ins["field"]})
                if op == "extram":
                    bad = True
                # A call with operand bundles is still a call graph edge.
                called = ins.get("call_op", op)
                if report_path and called in ("call", "invoke", "callbr") and "site" not in ins:
                    all_calls.append(dict(source=e["file"], caller=fn["name"], block=block,
                                          index=index, op=called, callee=ins["callee"],
                                          operand=ins["operand"], argc=len(ins["args"]),
                                          callees=ins.get("callees")))
                if op in ("atomicrmw", "cmpxchg", "fence"):
                    atomic_count += 1
            if not bad:
                parsed_fns += 1
        if lean and len(units) > 1:
            lean.write(f"end {namespace}\n\n")
    parse_time = time.time() - t1

    asm_count = sum(asm_kinds.values())
    total_ops = sum(ops.values())
    unknown = ops.get("extram", 0)
    report = {
        "target": target or {},
        "config_sources": len(cc),
        "tus_parsed": tus_parsed,
        "gep_fields": gep_fields,
        "functions_total": total_fns,
        "functions_extracted": parsed_fns,
        "coverage_pct": round(100.0 * parsed_fns / total_fns, 3) if total_fns else 0.0,
        "ops_total": total_ops,
        "ops_unknown": unknown,
        "inline_asm_calls": asm_count,
        "asm_kinds": dict(asm_kinds.most_common()),
        "atomic_ops": atomic_count,
        "op_counts": dict(ops.most_common()),
        "emit_seconds": round(emit_time, 1),
        "parse_seconds": round(parse_time, 1),
        "function_hashes": hashes,
        "btf_decl_tags": decl_tags,
        "calls": all_calls,
    }
    print(
        f"TUs={tus_parsed} funcs={total_fns} extracted={parsed_fns} "
        f"({report['coverage_pct']}%) ops={total_ops} unknown_ops={unknown} "
        f"asm={asm_count} atomics={atomic_count} "
        f"emit={emit_time:.1f}s parse={parse_time:.1f}s"
    )
    if report_path:
        with open(report_path, "w") as out:
            json.dump(report, out, indent=1)
    return 0 if unknown == 0 and parsed_fns == total_fns else 1


if __name__ == "__main__":
    sys.exit(main())
