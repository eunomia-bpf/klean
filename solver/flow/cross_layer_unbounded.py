"""ELF64 cutpoint extraction and kernel replay for a three-image write route.

The profile names the symbols and instruction windows, never their addresses.
Live mode reconstructs each window from an executable PT_LOAD and checks it
against the separate ledger. SHA-256 is recorded only for provenance.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[2]
LEDGER = ROOT / "docs/cross-layer-unbounded-ledger.json"
FIELDS = {
    "user": "prepare retry repeatBlock test epilogue invoke plt stop stopPLT".split(),
    "lib": "marshal bridge enter result tls quit terminate".split(),
    "os": "dispatch forward limit count reject buffer copy leave finish target".split(),
}
VALUES = "slot stopSlot cap maxError number stopNumber".split()
IMPORTS = (("plt", "marshal", "slot"), ("stopPLT", "quit", "stopSlot"))


def output(*args):
    return subprocess.run(args, check=True, text=True, capture_output=True,
                          env=dict(os.environ, LC_ALL="C")).stdout


class Image:
    def __init__(self, path):
        self.path = Path(path)
        self.data = self.path.read_bytes()
        if self.data[:6] != b"\x7fELF\x02\x01" or self.data[18:20] != b">\0":
            raise ValueError("expected little-endian x86-64 ELF")
        self.segments = []
        phoff, = struct.unpack_from("<Q", self.data, 32)
        stride, count = struct.unpack_from("<HH", self.data, 54)
        for i in range(count):
            kind, flags, off, va, _, length = struct.unpack_from(
                "<IIQQQQ", self.data, phoff + stride*i)
            if kind == 1 and flags & 1:
                self.segments.append((va, length, off))
        self.symbols = {}
        for line in output("readelf", "-sW", self.path).splitlines():
            cols = line.split()
            if len(cols) >= 8 and cols[3] in ("FUNC", "NOTYPE") and cols[6].isdigit():
                key = cols[7].split("@")[0]
                self.symbols.setdefault(key, set()).add((int(cols[1], 16), int(cols[2])))
        self.slots = {}
        for line in output("readelf", "-rW", self.path).splitlines():
            cols = line.split()
            if len(cols) >= 7 and cols[2] == "R_X86_64_JUMP_SLOT" and cols[5:] == ["+", "0"]:
                self.slots.setdefault(cols[4].split("@")[0], set()).add(int(cols[0], 16))

    def window(self, name, entry, size, instructions):
        start = instructions[0][0]
        raw = b"".join(row[1] for row in instructions)
        if not (entry <= start < start + len(raw) <= entry + size):
            raise ValueError(f"window outside {name}")
        off, = [off + start - va for va, length, off in self.segments
                if va <= start and start+len(raw) <= va+length]
        if self.data[off:off+len(raw)] != raw:
            raise ValueError(f"decoder bytes differ from installed bytes at {start:#x}")
        return dict(name=name, entry=entry, size=size, offset=start-entry, file_offset=off,
                    instructions=[dict(pc=pc, hex=data.hex(), asm=asm)
                                  for pc, data, asm in instructions])

    def decode(self, start, size):
        lines = output("llvm-objdump", "-d", f"--start-address={start}",
                       f"--stop-address={start+size}", self.path)
        insns = []
        pc = start
        for line in lines.splitlines():
            match = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s+)+)(.+)$", line)
            if not match:
                continue
            data = bytes.fromhex(match[2])
            if pc != int(match[1], 16) or "<unknown>" in match[3]:
                raise ValueError(f"incomplete disassembly at {pc:#x}")
            insns.append((pc, data, " ".join(match[3].split())))
            pc += len(data)
        if pc != start + size:
            raise ValueError(f"short disassembly at {pc:#x}")
        return insns

    def select(self, spec):
        name = spec["symbol"]
        (entry, size), = self.symbols[name]
        rows = self.decode(entry, size)
        if "match" in spec:
            indices = [i for i, row in enumerate(rows) if re.search(spec["match"], row[2])]
            if "occurrence" in spec:
                index = indices[spec["occurrence"]]
            else:
                index, = indices
        else:
            index = 0
        index -= spec.get("before", 0)
        count = spec.get("count", len(rows))
        if index < 0 or count <= 0 or index + count > len(rows):
            raise ValueError(f"invalid window in {name}")
        return self.window(name, entry, size, rows[index:index+count])

    def import_site(self, call, name):
        insn = call["instructions"][-1]
        data = bytes.fromhex(insn["hex"])
        if data[:1] != b"\xe8":
            raise ValueError("expected relative call")
        pc = insn["pc"] + 5 + struct.unpack("<i", data[1:])[0]
        rows = self.decode(pc, 6)
        if rows[0][1][:2] != b"\xff\x25":
            raise ValueError("expected RIP-relative PLT")
        slot = pc + 6 + struct.unpack("<i", rows[0][1][2:])[0]
        if self.slots[name] != {slot}:
            raise ValueError(f"relocation mismatch for {name}")
        return self.window(name, pc, 6, rows), slot


def extract(paths, profile):
    images = {layer: Image(paths[layer]) for layer in FIELDS}
    binding = {layer: {key: images[layer].select(spec) for key, spec in profile[layer].items()}
               for layer in FIELDS}
    for stub, dest, key in IMPORTS:
        call = "invoke" if stub == "plt" else "stop"
        binding["user"][stub], binding[key] = images["user"].import_site(
            binding["user"][call], binding["lib"][dest]["name"])

    def immediate(layer, role, index=0):
        asm = binding[layer][role]["instructions"][index]["asm"]
        return int(re.search(r"\$(-?(?:0x[\da-f]+|\d+))", asm)[1], 0)

    binding.update(cap=immediate("os", "limit"), maxError=-immediate("lib", "result", 1),
                   number=immediate("lib", "marshal", 5), stopNumber=immediate("lib", "terminate"))
    provenance = {k: dict(file=v.path.name, sha256=hashlib.sha256(v.data).hexdigest())
                  for k, v in images.items()}
    return binding, provenance


def record(items):
    return "⟨" + ",\n".join(items) + "⟩"


def site_term(site):
    pc = site["entry"] + site["offset"]
    code = []
    for insn in site["instructions"]:
        data = bytes.fromhex(insn["hex"])
        if pc != insn["pc"]:
            raise ValueError("noncontiguous instruction window")
        pc += len(data)
        code.append(str(list(data)))
    if not re.fullmatch(r"[\w.$@-]+", site["name"]):
        raise ValueError("invalid symbol spelling")
    return record([json.dumps(site["name"]), str(int(site["entry"])), str(int(site["size"])),
                   str(int(site["offset"])), "[" + ",".join(code) + "]"])


def term(binding):
    return record([record([site_term(binding[layer][key]) for key in fields])
                   for layer, fields in FIELDS.items()] + [str(int(binding[k])) for k in VALUES])


HEADER = """import Solver.Certificate.CrossLayerUnbounded
open Solver.Certificate.CrossLayerUnbounded
"""

PROOFS = """
theorem binding_checked : checkBinding reference extracted = true := by decide +kernel
def linked : LinkedTriple := ⟨extracted, (checkBinding_sound binding_checked).2⟩

theorem linked_success (payload : Array UInt8) (n : Nat) (F : Frame)
    (bound : n ≤ payload.size) (valid : F.Valid) :
    Total ⟨linked, payload, n, F, .copy, none⟩ n (payload.extract 0 n) none ∧
    Total ⟨linked, payload, n, F, .discard, none⟩ n #[] none :=
  ⟨cross_layer_unbounded_write_total linked payload n F .copy bound valid,
   cross_layer_unbounded_write_total linked payload n F .discard bound valid⟩

theorem linked_failure (payload : Array UInt8) (n : Nat) (err : ErrorOutcome)
    (F : Frame) (sink : ObservedSink) (bound : n ≤ payload.size) (valid : F.Valid)
    (ok : err.Valid linked.image.maxError linked.image.cap n) :
    Total ⟨linked, payload, n, F, sink, some err⟩ err.result
      (sink.output (payload.extract 0 err.count)) err.error :=
  cross_layer_unbounded_failure_safe linked payload n err F sink bound valid ok

theorem linked_installed (payload : Array UInt8) (first n : Nat) (base : X86.Val)
    (sink : ObservedSink) (raw : Int) (bound : first + n ≤ payload.size)
    (lo : -(linked.image.maxError : Int) ≤ raw) (hi : raw ≤ (linked.image.cap : Int))
    (accepted : raw.toNat ≤ n) (rt : Runtime) (a : Native)
    (h : Connectors rt ⟨linked, payload, first, n, base, sink, raw, bound, lo, hi, accepted⟩)
    (dom : rt.domain a)
    (start : Invocation.call ⟨linked, payload, first, n, base, sink, raw, bound, lo, hi, accepted⟩ a) :
    Solver.Core.MustReach rt.step (fun k => Invocation.written
      ⟨linked, payload, first, n, base, sink, raw, bound, lo, hi, accepted⟩ k ∧
      Solver.Core.MustReach rt.step (fun z => Invocation.returnedToCaller
        ⟨linked, payload, first, n, base, sink, raw, bound, lo, hi, accepted⟩ z ∧
        Solver.Core.MustReach rt.step (Retired linked.image.os.target) z) k) a :=
  cross_layer_installed h a dom start

theorem linked_every_length (n : Nat) :
    Nonempty {x : Payload × Frame // x.1.size = n ∧ x.2.Valid ∧
      Total ⟨linked, x.1, n, x.2, .copy, none⟩ n x.1 none ∧
      Total ⟨linked, x.1, n, x.2, .discard, none⟩ n #[] none} := by
  obtain ⟨⟨x, size, ok, _⟩⟩ := cross_layer_satisfiable_forall_len n
  have run := linked_success x.1 n x.2 (Nat.le_of_eq size.symm) ok
  rw [Array.extract_eq_self_of_le (Nat.le_of_eq size)] at run
  exact ⟨⟨x, size, ok, run⟩⟩

theorem linked_batch (payload : Array UInt8) (n : Nat) (F : Frame) (sink : ObservedSink)
    (bound : n ≤ payload.size) (valid : F.Valid) (resident : Resident F payload n)
    (fits : n < 2^64) (rt : Runtime) (a : Native) :
    let b : Batch := ⟨linked, payload, n, F, sink, bound, valid, resident, fits⟩
    BatchLinks rt b → b.loop rt 0 a →
    b.stream rt (sink.output (payload.extract 0 n)) 0 #[] a ∧
    Solver.Core.MustReach rt.step (fun z => b.loop rt n z ∧ b.exited rt z) a ∧
    ∀ index, index < n → Solver.Core.MustReach rt.step
      (fun k => ∃ j, ∃ more : j < n, j ≤ index ∧ index < j + b.amount j ∧ (b.part j more).written k) a :=
  fun links start => ⟨cross_layer_batch_stream links a start, cross_layer_batch_total links a start,
    cross_layer_batch_observed links a start⟩

theorem linked_read_stream (payload : Array UInt8) (n : Nat) (F : Frame)
    (sink : ObservedSink) (bound : n ≤ payload.size) (valid : F.Valid)
    (pending : Nat → X86.Mem → Prop) (rt : Runtime) (a : Native) :
    let r : Reader := ⟨linked, payload, n, F, sink, bound, valid, pending⟩
    ReadLinks rt r → r.atRead rt 0 a →
    Total ⟨linked, payload, n, F, sink, none⟩ n (sink.output (payload.extract 0 n)) none ∧
    r.observes rt (sink.output (payload.extract 0 n)) 0 #[] a ∧
    Solver.Core.MustReach rt.step (fun z => r.atRead rt n z ∧
      Solver.Core.MustReach rt.step (Retired linked.image.os.target) z) a :=
  fun links start => ⟨cross_layer_unbounded_write_total linked payload n F sink bound valid,
    cross_layer_read_stream links a start⟩

#print axioms linked_read_stream
#print axioms linked_batch
#print axioms linked_installed
#print axioms linked_every_length
#print axioms binding_checked
#print axioms linked_success
#print axioms linked_failure
#print axioms cross_layer_satisfiable_forall_len
"""


def emit(reference, extracted):
    return (HEADER + "def reference : LinkedBindingCert := " + term(reference) +
            "\ndef extracted : LinkedBindingCert := " + term(extracted) + "\n" + PROOFS)


def replay(source):
    run = subprocess.run(["lake", "env", "lean", "-j1", "-M4096", "-D", "warningAsError=true",
                          "--stdin"], input=source, cwd=ROOT, text=True, capture_output=True,
                         env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"))
    report = run.stdout + run.stderr
    if run.returncode:
        raise RuntimeError(report)
    for row in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", report):
        if set(row.replace(",", " ").split()) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(row)
    return report


def signatures():
    """Collect the checked declarations, retaining binders and dependent hypotheses."""
    library = (ROOT / "solver/Solver/Certificate/CrossLayerUnbounded.lean").read_text()
    names = ("cross_layer_unbounded_write_total", "cross_layer_unbounded_failure_safe",
             "cross_layer_satisfiable_forall_len", "cross_layer_installed",
             "cross_layer_batch_total", "cross_layer_batch_observed", "cross_layer_batch_stream",
             "stage_interval", "cross_layer_read_stream", "prepared_call", "repeat_read",
             "remaining_test", "installed_sysret", "batch_return", "errno_return")
    result = {}
    for source, selected in ((library, names), (PROOFS, re.findall(r"^theorem (\w+)", PROOFS, re.M))):
        for name in selected:
            declaration = source.split("theorem " + name + " ", 1)[1]
            end = re.search(r" :=(?: by\b|\n|$)", declaration)
            result[name] = "theorem " + name + " " + " ".join(declaration[:end.start()].split())
    return result


def relocations(binding):
    return [dict(kind="R_X86_64_JUMP_SLOT", symbol=binding["lib"][dest]["name"],
                 plt=binding["user"][stub]["entry"], slot=binding[key],
                 target=binding["lib"][dest]["entry"])
            for stub, dest, key in IMPORTS]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("images", type=Path, nargs=3, metavar="ELF")
    parser.add_argument("--ledger", type=Path, default=LEDGER)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit", action="store_true", help="print the checked Lean source")
    mode.add_argument("--record", action="store_true",
                      help="print a new reference for the supplied profile and ELF triple")
    args = parser.parse_args()
    ledger = json.loads(args.ledger.read_text())
    extracted, images = extract(dict(zip(FIELDS, args.images)), ledger["profile"])
    reference = extracted if args.record else ledger["binding"]
    source = emit(reference, extracted)
    report = replay(source)
    if args.record:
        print(json.dumps(dict(profile=ledger["profile"], images=images, binding=extracted,
                              relocations=relocations(extracted), theorems=signatures()),
                         indent=2, ensure_ascii=False))
    else:
        print(source if args.emit else report, end="")


if __name__ == "__main__":
    main()
