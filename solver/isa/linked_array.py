"""Replay ordered LLVM pointer initializers against a fixed-address ELF64 load."""
from hashlib import sha256
from pathlib import Path
import re
import struct
import subprocess
import sys

import imports
import pointers

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
sys.path.insert(0, str(ROOT / "extractor/elf"))
import indirect_targets
from extract_asm_regions import Elf


def initializer(ir, name):
    """Reject partial arrays, mutable definitions and ambiguous names."""
    key = "@" + name
    candidates = []
    for path in sorted(ir.rglob("*.ll")):
        raw = path.read_bytes()
        if (key + " =").encode() in raw:
            candidates.append(raw)
    texts = [raw.decode() for raw in candidates]
    ambiguous = indirect_targets.ambiguous_globals(texts)
    definitions = []
    for raw, text in zip(candidates, texts):
        roots, slots, _ = indirect_targets.initializers(text, set(), ambiguous)
        if key in roots:
            definitions.append((sha256(raw).hexdigest(), roots[key], slots))
    if len(definitions) != 1:
        raise ValueError(f"expected one immutable definition of {name}")
    digest, ty, slots = definitions[0]
    array = re.fullmatch(r"\[(\d+) x ptr\]", ty)
    if not array or not 0 < int(array[1]) <= len(slots):
        raise ValueError(f"incomplete pointer array: {name}")
    names = []
    for i in range(int(array[1])):
        slot = slots.get((key, i))
        if slot is None or len(slot.initial) != 1:
            raise ValueError(f"unresolved pointer at {name}[{i}]")
        names.append(next(iter(slot.initial)))
    return digest, names


def symbols(elf, wanted):
    result = {}
    for table, section in enumerate(elf.sections):
        if section[1] != 2:  # SHT_SYMTAB
            continue
        strings = elf.section(section[6])
        for index, (pos, info, _, idx, addr, size) in enumerate(
                struct.iter_unpack("<IBBHQQ", elf.section(table))):
            if not idx or not size:
                continue
            name = strings[pos:strings.index(0, pos)].decode(errors="replace")
            if name not in wanted:
                continue
            if name in result or info & 15 != wanted[name]:
                raise ValueError(f"ambiguous or unexpected symbol: {name}")
            result[name] = dict(name=name, table=table, index=index, addr=addr, size=size)
    if missing := wanted.keys() - result.keys():
        raise ValueError(f"missing ELF symbols: {sorted(missing)}")
    return result


def literal(symbol):
    return (f"⟨{list(symbol['name'].encode())}, {symbol['table']}, {symbol['index']}, "
            f"{symbol['addr']}, {symbol['size']}⟩")


def array_body(elf, loads, name, names):
    if elf.kind != 2:
        raise ValueError("expected a fixed-address ELF executable")
    syms = symbols(elf, {name: 1, **dict.fromkeys(names, 2)})
    obj, targets = syms[name], [syms[n] for n in names]

    def segment(sym):
        info = pointers.locate(loads, sym["addr"], sym["size"])
        if info is None:
            raise ValueError(f"unbacked ELF symbol: {sym['name']}")
        return info[0]

    data = segment(obj)
    segments = {segment(t) for t in targets}
    if len(segments) != 1:
        raise ValueError("expected all destinations in one executable segment")
    text = segments.pop()
    lines = [
        "open Solver.Certificate.LinkedArray",
        f"def arrayObject : Symbol := {literal(obj)}",
        f"def destinations : List Symbol := [{', '.join(map(literal, targets))}]",
        "theorem indexedLoad : Verified binary image arrayObject destinations :=",
        f"  verified parsed ok{data} mem{data} ok{text} mem{text} (by decide +kernel)",
        "run_cmd unless Klean.constantOk (← Lean.getEnv) ``indexedLoad do "
        'throwError "indexed load audit failed"']
    return obj, targets, text, "\n".join(lines) + "\n"


def proposal(elf, name, names):
    loads, lines = pointers.header(elf.data, elf.path)
    obj, targets, _, body = array_body(elf, loads, name, names)
    return obj, targets, "\n".join(["import Solver.Certificate.LinkedArray", *lines, body])


def replay(image, ir, name):
    elf = Elf(image.resolve())
    digest, names = initializer(ir, name)
    obj, targets, proof = proposal(elf, name, names)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, cwd=ROOT, check=True)
    return report(image, elf, digest, obj, targets)


def report(image, elf, digest, obj, targets):
    if image.read_bytes() != elf.data:
        raise ValueError("ELF changed during array replay")
    n = len(targets)
    return dict(property="ordered absolute function pointers in the initial ELF load",
                theorem="Solver.Certificate.LinkedArray.verified",
                unit="array slot", sha256=sha256(elf.data).hexdigest(),
                ir_sha256=digest,
                array=obj, destinations=targets, distinct_addresses=len({t["addr"] for t in targets}),
                tiers=dict(Extracted=n, LocallyCertified=n, ConditionallyMachineVerified=n,
                           ClosedForProperty=n))


def load_end(data, loads):
    """Use p_memsz so the proposed placement also leaves room for zero fill."""
    off, = struct.unpack_from("<Q", data, 32)
    stride, = struct.unpack_from("<H", data, 54)
    return max(va + struct.unpack_from("<Q", data, off + i * stride + 40)[0]
               for i, (va, _, _, _) in loads.items())


def replay_with_imports(image, ir, name, provider, work, expected):
    """Reuse the client load map and the actual import receipts in one proof."""
    elf = Elf(image.resolve())
    digest, names = initializer(ir, name)
    loads, _ = pointers.load_map(elf.data, elf.path)
    obj, targets, text, body = array_body(elf, loads, name, names)
    library = provider.read_bytes()
    mappings, _ = pointers.load_map(library, provider)
    bias = (load_end(elf.data, loads) + 4095) // 4096 * 4096
    # A second placement just past the first provider copy, so the two never coincide.
    alternate = (bias + load_end(library, mappings) + 4095) // 4096 * 4096
    rebase = alternate + load_end(library, mappings) <= 2**64
    fetch = []
    if bias + load_end(library, mappings) <= 2**64:
        # The address is only a proposal. Recheck the entire shifted image in Lean.
        fetch = [
            f"def providerBias : Nat := {bias}",
            "theorem installedFetch : Fetched binary Provider.binary image Provider.image providerBias bindings :=",
            "  fetched parsed Provider.parsed (by",
            "    simp only [check, joined, image, Provider.image, segments, Provider.segments,",
            "      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.all_cons,",
            "      List.all_nil, Mapping.segment, File.segment_size] <;> decide +kernel) installedSlots",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``installedFetch do "
            'throwError "installed import fetch audit failed"',
            "theorem importMemory (prior : X86.Mem) (writes : List (Nat × X86.Val))",
            "    (sites : ∀ w ∈ writes, w.1 ∈ bindings.map Row.site) :",
            "    MemoryPreserved image Provider.image providerBias bindings prior",
            "      (relocate (Solver.EndToEnd.LinkedPointer.store",
            "        (joined image Provider.image providerBias) prior) writes) :=",
            "  memoryPreserved installedFetch prior writes sites",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``importMemory do "
            'throwError "import memory audit failed"',
            "theorem joint : JointFetch binary Provider.binary image Provider.image providerBias "
            f"seg{text} arrayObject destinations bindings :=",
            "  jointFetch installedFetch stableFetch",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``joint do "
            'throwError "joint function fetch audit failed"',
            "theorem stages : PartialFetch binary Provider.binary image Provider.image providerBias "
            f"seg{text} arrayObject destinations bindings :=",
            "  partialFetch joint slotCheck",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``stages do "
            'throwError "partial installation audit failed"',
            "theorem decoded : JointDecode binary Provider.binary image Provider.image providerBias "
            f"seg{text} arrayObject destinations bindings :=",
            "  jointDecode joint",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``decoded do "
            'throwError "installed instruction decode audit failed"']
    if rebase:
        fetch += [
            f"def alternateBias : Nat := {alternate}",
            "theorem relocated : Rebased binary Provider.binary image Provider.image providerBias "
            f"alternateBias seg{text} arrayObject destinations bindings :=",
            "  rebased joint (by",
            "    simp only [check, joined, image, Provider.image, segments, Provider.segments,",
            "      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.all_cons,",
            "      List.all_nil, Mapping.segment, File.segment_size] <;> decide +kernel)",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``relocated do "
            'throwError "second placement audit failed"']

    def extend(client, rows):
        if client != elf.data:
            raise ValueError("import replay used a different image")
        indices = range(len(rows))
        row_list = ", ".join(f"row{i}" for i in indices)
        receipts = "".join(f".cons match{i} (" for i in indices) + ".nil" + ")" * len(rows)
        preamble = ("import Solver.Certificate.LinkedArrayDecode\n"
                    "import Solver.Certificate.LinkedArrayMemory\n"
                    "import Solver.Certificate.LinkedArrayRebase\n")
        return preamble, "\n".join([
            "namespace Client", body,
            f"def bindings : List Row := [{row_list}]",
            "theorem checked : Imports binary Provider.binary bindings :=",
            f"  {receipts}",
            "theorem slotCheck : checkSlots bindings = true := by decide +kernel",
            "theorem installedSlots : Installed binary Provider.binary bindings :=",
            "  installed checked slotCheck",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``installedSlots do "
            'throwError "import installation audit failed"',
            "theorem stableSlots : StableInstallation binary Provider.binary bindings :=",
            "  stableInstallation installedSlots",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``stableSlots do "
            'throwError "import replay stability audit failed"',
            "theorem stableLoad : Preserved binary Provider.binary image arrayObject destinations bindings :=",
            "  preserved indexedLoad checked (by decide +kernel)",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``stableLoad do "
            'throwError "relocated array audit failed"',
            f"theorem stableFetch : PreservedCode binary Provider.binary image seg{text} "
            "arrayObject destinations bindings :=",
            f"  preservedCode stableLoad ok{text} mem{text} (by decide +kernel)",
            "run_cmd unless Klean.constantOk (← Lean.getEnv) ``stableFetch do "
            'throwError "relocated function fetch audit failed"',
            *fetch,
            "end Client", ""])

    relocations = imports.replay(image, provider, work, expected, extend=extend)
    if provider.read_bytes() != library:
        raise ValueError("provider changed during array replay")
    relocations["installation"] = dict(
        property="each slot reads its biased provider entry after any ordering of all listed writes",
        theorem="Solver.Certificate.LinkedArray.installed",
        unit="function relocation slot", tiers=relocations["tiers"].copy())
    relocations["replay_stability"] = dict(
        property="at fixed bias, permuting a complete installation then retrying any listed "
                 "writes preserves every byte read",
        theorem="Solver.Certificate.LinkedArray.stableInstallation",
        unit="function relocation batch", relocation_count=len(relocations["entries"]),
        tiers=dict(Extracted=1, LocallyCertified=1, ConditionallyMachineVerified=1, ClosedForProperty=1))
    if fetch:
        relocations["partial_fetch"] = dict(
            property="at every installation cut, dispatch and bound imports fetch file bytes "
                     "and pending slots retain their original words",
            theorem="Solver.Certificate.LinkedArray.partialFetch", provider_bias=bias,
            unit="function relocation slot", tiers=relocations["tiers"].copy())
        relocations["memory_preservation"] = dict(
            property="writes at listed slots preserve provider bytes, other client bytes and unmapped memory",
            theorem="Solver.Certificate.LinkedArray.memoryPreserved", provider_bias=bias,
            relocation_count=len(relocations["entries"]), unit="joint load layout",
            tiers=dict(Extracted=1, LocallyCertified=1, ConditionallyMachineVerified=1, ClosedForProperty=1))
        relocations["code_fetch"] = dict(
            property="fetch through each installed slot agrees with the shifted provider's file bytes",
            theorem="Solver.Certificate.LinkedArray.fetched", provider_bias=bias,
            unit="function relocation slot", tiers=relocations["tiers"].copy())
    table = report(image, elf, digest, obj, targets)
    table["preservation"] = dict(
        property="indexed loads after arbitrary eight-byte writes at checked function relocation sites",
        theorem="Solver.Certificate.LinkedArray.preserved",
        unit="array slot", relocation_count=len(relocations["entries"]), tiers=table["tiers"].copy())
    table["code_fetch"] = dict(
        property="x86 fetch through each relocated array slot agrees with the executable file bytes",
        theorem="Solver.Certificate.LinkedArray.preservedCode",
        unit="array slot", relocation_count=len(relocations["entries"]), tiers=table["tiers"].copy())
    if fetch:
        table["installed_fetch"] = dict(
            property="dispatch and installed import fetches agree with both files in the same memory",
            theorem="Solver.Certificate.LinkedArray.jointFetch", provider_bias=bias,
            unit="array slot", relocation_count=len(relocations["entries"]), tiers=table["tiers"].copy())
        table["installed_fetch"]["decode"] = dict(
            property="exact x86-64 decode agrees with each file for all in-bounds windows, including failures",
            theorem="Solver.Certificate.LinkedArray.jointDecode")
    if rebase:
        table["rebased_fetch"] = dict(
            property="complete installations at two provider placements, in any orders, agree on "
                     "dispatch and import fetches, client bytes outside the slots and provider bytes",
            theorem="Solver.Certificate.LinkedArray.rebased", provider_biases=[bias, alternate],
            unit="array slot", relocation_count=len(relocations["entries"]), tiers=table["tiers"].copy())
    return table, relocations
