"""Exercise ordered pointer replay and rejection on a freestanding x86-64 ELF."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import linked_array as arrays

SOURCE = """
extern int left(void), right(void);
unsigned char padding[32768];
int first(void) { return left(); }
int second(void) { return right(); }
int (*const choices[])(void) = {first, first, second};
int dispatch(unsigned i) { return i < 3 ? choices[i]() : 0; }
"""


def check(work):
    src, image = work / "table.c", work / "table"
    src.write_text(SOURCE)
    cc = ["clang", "-target", "x86_64-linux-gnu", "-ffreestanding", "-O2",
          "-fcf-protection=branch", src]
    subprocess.run([*cc, "-S", "-emit-llvm", "-o", work / "table.ll"], check=True)
    provider = work / "functions.so"
    subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-shared",
                    "-O2", "-fcf-protection=none", "-x", "c", "-", "-o", provider], check=True, text=True,
                   input="unsigned char tail[4096]; int left(void) { return 1; } int right(void) { return 2; }")
    subprocess.run([*cc, "-nostdlib", "-no-pie", "-Wl,-e,dispatch", provider, "-o", image],
                   check=True)
    _, names = arrays.initializer(work, "choices")
    assert names == ["first", "first", "second"]
    elf = arrays.Elf(image)
    obj, targets, proof = arrays.proposal(elf, "choices", names)
    loads, _ = arrays.pointers.header(elf.data, image)

    def mapping(sym):
        index, _, _ = arrays.pointers.locate(loads, sym["addr"], sym["size"])
        return f"seg{index}"

    inspect = f"Solver.Certificate.LinkedArray.inspect binary {mapping(obj)} {mapping(targets[0])}"
    # Preserve the target set while changing the order, count or a symbol name.
    for invalid in (targets[::-1], targets[1:], [dict(targets[0], name="second"), *targets[1:]]):
        values = ", ".join(map(arrays.literal, invalid))
        proof += f"example : {inspect} arrayObject [{values}] = false := by decide +kernel\n"
    proof = "import Solver.Certificate.LinkedArrayReloc\n" + proof
    # Exactly adjacent spans are legal. Moving one byte inward must reject.
    start, end = obj["addr"], obj["addr"] + obj["size"]
    for site, ok in [(start - 8, True), (start - 7, False), (start + 8, False),
                     (end - 1, False), (end, True), (2**64 - 8, True), (2**64 - 7, False)]:
        proof += f"example : separate arrayObject {site} = {str(ok).lower()} := by decide +kernel\n"
    proof += "example : separate { arrayObject with addr := 2^64 - 1 } 0 = false := by decide +kernel\n"
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=proof, text=True, cwd=ROOT, check=True)
    table, imports = arrays.replay_with_imports(image, work, "choices", provider, work, ["left", "right"])
    assert table["destinations"] == targets
    assert table["preservation"]["tiers"]["ClosedForProperty"] == 3
    assert table["preservation"]["relocation_count"] == len(imports["entries"]) == 2
    assert table["code_fetch"]["tiers"]["ClosedForProperty"] == 3
    assert table["code_fetch"]["relocation_count"] == 2
    assert table["distinct_addresses"] == 2
    assert imports["installation"]["tiers"] == imports["tiers"]
    assert imports["installation"]["tiers"]["ClosedForProperty"] == 2
    assert imports["installation"]["theorem"] == "Solver.Certificate.LinkedArray.installed"
    stability = imports["replay_stability"]
    assert stability["theorem"] == "Solver.Certificate.LinkedArray.stableInstallation"
    assert stability["relocation_count"] == 2
    assert stability["tiers"] == {tier: 1 for tier in imports["tiers"]}
    fetch = imports["code_fetch"]
    memory = imports["memory_preservation"]
    assert memory["theorem"] == "Solver.Certificate.LinkedArray.memoryPreserved"
    assert memory["provider_bias"] == fetch["provider_bias"]
    assert memory["relocation_count"] == 2
    assert memory["tiers"]["ClosedForProperty"] == 1
    joint = table["installed_fetch"]
    assert joint["theorem"] == "Solver.Certificate.LinkedArray.jointFetch"
    assert joint["decode"]["theorem"] == "Solver.Certificate.LinkedArray.jointDecode"
    assert joint["tiers"] == table["tiers"]
    assert joint["provider_bias"] == fetch["provider_bias"]
    assert joint["relocation_count"] == len(imports["entries"])
    assert fetch["tiers"] == imports["tiers"]
    assert fetch["theorem"] == "Solver.Certificate.LinkedArray.fetched"
    assert fetch["provider_bias"] >= max(va + size for va, _, size, _ in loads.values()) + 32768
    stages = imports["partial_fetch"]
    assert stages["theorem"] == "Solver.Certificate.LinkedArray.partialFetch"
    assert stages["tiers"] == imports["tiers"]
    assert stages["provider_bias"] == joint["provider_bias"]

    code = (work / "imports.proof").read_text() + "\nopen Client Solver.Certificate.LinkedArray\n"
    code += f"example : providerBias = {fetch['provider_bias']} := rfl\n"
    code = "import Solver.Certificate.LinkedArrayRetry\n" + code
    # A one-byte overlap or wrap must fail, but touching ends are allowed.
    code += "def spanAt (a : Nat) : Image := ⟨0, [⟨a, ByteArray.empty, 8, false, true⟩]⟩\n"
    for bias, ok in [(15, False), (16, True), (2**64 - 8, True), (2**64 - 7, False)]:
        code += (f"example : check (joined (spanAt 8) (spanAt 0) {bias}) "
                 f"= {str(ok).lower()} := by decide +kernel\n")
    # Admission checks are independent of the data and code footprint tests.
    for a, b, ok in [(0, 8, True), (8, 0, True), (0, 0, False), (0, 7, False),
                     (7, 0, False), (0, 2**64 - 8, True), (0, 2**64 - 7, False)]:
        code += (f"example : checkSlots [{{ row0 with site := {a} }}, {{ row1 with site := {b} }}] "
                 f"= {str(ok).lower()} := by decide +kernel\n")
    code += "example : checkSlots [{ row0 with site := 2^64 - 7 }] = false := by decide +kernel\n"
    # Reversing the complete batch and retrying just one binding leaves every byte intact.
    code += """
example (m : X86.Mem) (bias q : X86.Val) :
    (install m bias [row1, row0]).read q = (install m bias bindings).read q :=
  stableSlots.reads m bias [row1, row0] [] (List.Perm.swap _ _ []) (by simp) q
example (m : X86.Mem) (bias q : X86.Val) :
    (install (install m bias [row1, row0]) bias [row0, row0]).read q =
      (install m bias bindings).read q :=
  stableSlots.reads m bias [row1, row0] [row0, row0] (List.Perm.swap _ _ [])
    (by simp [List.subset_def, bindings]) q
"""
    outside = max(row["site"] for row in imports["entries"]) + 8
    code += (f"example (m : X86.Mem) (bias : X86.Val) : (install m bias bindings).read {outside} "
             f"= m.read {outside} := install_frame m bias bindings {outside} "
             "(by simp only [bindings, List.forall_mem_cons]; decide +kernel)\n")
    # Both paths below use this exact store, with the proposed bindings reversed.
    code += (
        "def installedMemory (prior : X86.Mem) := install (Solver.EndToEnd.LinkedPointer.store\n"
        "  (joined image Provider.image providerBias) prior) (BitVec.ofNat 64 providerBias) [row1, row0]\n")
    order = "prior [row1, row0] (List.Perm.swap _ _ [])"
    memory = "(Solver.EndToEnd.LinkedBlock.mirror (installedMemory prior))"
    for i, target in enumerate(targets):
        size = target["size"]
        _, pos, _ = arrays.pointers.locate(loads, target["addr"], size)
        receipt = f"(joint.dispatch {order} {i} (by decide +kernel))"
        pc = f"(layout arrayObject.addr destinations.length).load {memory} {i}"
        code += (f"example (prior : X86.Mem) : {pc} = {target['addr']} := "
                 f"{receipt}.1.trans (by decide +kernel)\n")
        # All three slots, including the repeated target, land on ENDBR64.
        code += (
            f"example (prior : X86.Mem) : Solver.Binary.decode (fetch {memory} "
            f"(BitVec.ofNat 64 ({pc}) + 0).toNat 4) = some (.user ⟨.endbr64, 4⟩) :=\n"
            f"  (decoded.dispatch {order} {i} (by decide +kernel) 0 4 (by decide +kernel)).decode.trans "
            "(by decide +kernel)\n")
        for off, n in [(0, size), (size - 1, 1)]:
            code += (
                "example (prior : X86.Mem) :\n"
                f"    Solver.Isa.Jit.Expansion.X64.fetch (installedMemory prior) "
                f"(BitVec.ofNat 64 ({pc}) + {off}) {n} = {list(elf.data[pos + off:pos + off + n])} :=\n"
                f"  ({receipt}.2 {off} {n} (by decide +kernel)).trans (by decide +kernel)\n")

    # Check the actual qword values independently, with the first site written last.
    bias = 0x100000
    data = provider.read_bytes()
    library, _ = arrays.pointers.load_map(data, provider)
    # Write just one slot twice, with unrelated values. The last byte of
    # each zero-filled tail and the prior byte outside both images survive.
    code += """
open Solver.EndToEnd.LinkedBlock
def repeated : List (Nat × X86.Val) := [(row0.site, 17), (row0.site, 42)]
def afterWrites (prior : X86.Mem) := relocate (Solver.EndToEnd.LinkedPointer.store
  (joined image Provider.image providerBias) prior) repeated
theorem kept (prior : X86.Mem) :
    MemoryPreserved image Provider.image providerBias bindings prior (afterWrites prior) :=
  importMemory prior repeated (by simp [repeated, bindings])
example (prior : X86.Mem) : mirror (afterWrites prior) 0 = mirror prior 0 :=
  (kept prior).outside 0 (by
    simp only [Solver.Machine.Image.find, joined, image, Provider.image, segments,
      Provider.segments, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.find?_cons, List.find?_nil] <;> decide +kernel)
"""
    for raw, mapping_set, side in [(elf.data, loads, "client"), (data, library, "provider")]:
        last = max(mapping_set, key=lambda i: mapping_set[i][0])
        base, _, size, _ = mapping_set[last]
        addr = arrays.load_end(raw, mapping_set) - 1
        assert addr >= base + size
        shifted = addr + (fetch["provider_bias"] if side == "provider" else 0)
        member = f"Provider.mem{last}" if side == "provider" else f"mem{last}"
        away = "" if side == "provider" else " (by simp [OutsideSlots, bindings, row0, row1])"
        code += (
            f"example (prior : X86.Mem) : mirror (afterWrites prior) {shifted} = 0 := by\n"
            f"  refine ((kept prior).{side} _ {member} {addr} (by decide +kernel){away}).trans ?_\n"
            "  unfold Segment.byte\n"
            "  rw [getElem?_neg]\n"
            "  · rfl\n"
            "  · simp only [Mapping.segment, File.segment_size] <;> decide +kernel\n")

    for i, row in enumerate(imports["entries"]):
        code += (f"example : (install {{}} {bias} [row1, row0]).readSize .q {row['site']} "
                 f"= {bias + row['pc']} := by decide +kernel\n")
        code += (f"example (m : X86.Mem) : (install m {bias} [row1, row0]).readSize .q {row['site']} "
                 f"= {bias + row['pc']} := (installedSlots.2 m {bias} [row1, row0] "
                 f"(List.Perm.swap _ _ []) row{i} (by simp [bindings])).2\n")
        # Read the pointer back and check the endpoints and the distinct function bodies.
        size = row["size"]
        seg, pos, _ = arrays.pointers.locate(library, row["pc"], size)
        imported = f"decoded.imported {order} row{i} (by simp [bindings]) Provider.seg{seg} match{i}"
        entry = f"(installedMemory prior).readSize .q {row['site']}"
        value = {"left": 1, "right": 2}[row["name"]]
        # A truncated MOV and a MOV with trailing RET both fail exact decoding.
        for off, n, expected in [
            (0, 4, "none"), (0, 6, "none"),
            (0, 5, f"some (.user ⟨.mov .d (.reg .rax) (.imm {value}), 5⟩)"),
            (5, 1, "some (.user ⟨.ret, 1⟩)"),
        ]:
            code += (
                f"example (prior : X86.Mem) : Solver.Binary.decode (fetch {memory} "
                f"({entry} + {off}).toNat {n}) = {expected} :=\n"
                f"  ({imported} {off} {n} (by decide +kernel)).decode.trans (by decide +kernel)\n")
        chunks = f"[[184, {value}, 0, 0, 0], [195]]"
        code += (
            f"example (prior : X86.Mem) : Solver.Binary.Bound "
            f"(Solver.Binary.layout ({entry} + 0).toNat {chunks}) {memory} :=\n"
            f"  ({imported} 0 6 (by decide +kernel)).bound {chunks} (by decide +kernel)\n")
        for off, n in [(0, 1), (size - 1, 1), (0, size)]:
            code += (
                "example (prior : X86.Mem) :\n"
                "    let m := installedMemory prior\n"
                f"    Solver.Isa.Jit.Expansion.X64.fetch m (m.readSize .q {row['site']} + {off}) {n} "
                f"= {list(data[pos + off:pos + off + n])} :=\n"
                f"  (joint.imports.fetch row{i} (by simp [bindings]) Provider.seg{seg} match{i} prior\n"
                f"    [row1, row0] (List.Perm.swap _ _ []) {off} {n} (by decide +kernel)).trans (by decide +kernel)\n")

    # Install at both placements with opposite write orders and unrelated prior stores.
    rebase = table["rebased_fetch"]
    assert rebase["theorem"] == "Solver.Certificate.LinkedArray.rebased"
    assert rebase["tiers"] == table["tiers"] and rebase["relocation_count"] == 2
    first, second = rebase["provider_biases"]
    assert first == fetch["provider_bias"]
    assert second >= first + max(va + size for va, _, size, _ in library.values())
    code += f"example : alternateBias = {second} := rfl\n"
    swapped = "[row1, row0] bindings (List.Perm.swap _ _ []) (.refl _)"
    for i, row in enumerate(imports["entries"]):
        size = row["size"]
        seg, pos, _ = arrays.pointers.locate(library, row["pc"], size)
        code += (f"example (prior prior' : X86.Mem) :=\n"
                 f"  show _ = {first + row['pc']} ∧ _ = {second + row['pc']} ∧ _ from\n"
                 f"    relocated.pointers prior prior' {swapped} row{i} (by simp [bindings])\n")
        code += (
            "example (prior prior' : X86.Mem) :\n"
            "    let m := placed image Provider.image alternateBias prior' bindings\n"
            f"    Solver.Isa.Jit.Expansion.X64.fetch m (m.readSize .q {row['site']} + 0#64) {size} "
            f"= {list(data[pos:pos + size])} :=\n"
            f"  (relocated.imported row{i} (by simp [bindings]) Provider.seg{seg} match{i} prior prior' "
            f"{swapped}\n    0 {size} (by decide +kernel)).symm.trans\n"
            f"    ((relocated.base.imports.fetch row{i} (by simp [bindings]) Provider.seg{seg} match{i} prior\n"
            f"      [row1, row0] (List.Perm.swap _ _ []) 0 {size} (by decide +kernel)).trans (by decide +kernel))\n")
    for i, target in enumerate(targets):
        code += (f"example (prior prior' : X86.Mem) :=\n"
                 f"  (relocated.dispatched prior prior' {swapped} {i} (by decide +kernel)).2 0 "
                 f"{target['size']} (by decide +kernel)\n")
    # The first byte of the provider's first segment moves with the placement.
    low = min(library, key=lambda i: library[i][0])
    head = library[low][0]
    code += (f"example (prior prior' : X86.Mem) :\n"
             f"    Solver.EndToEnd.LinkedBlock.mirror (placed image Provider.image providerBias prior "
             f"[row1, row0]) (UInt64.ofNat ({head} + providerBias)) =\n"
             f"    Solver.EndToEnd.LinkedBlock.mirror (placed image Provider.image alternateBias prior' "
             f"bindings) (UInt64.ofNat ({head} + alternateBias)) :=\n"
             f"  relocated.providerBytes prior prior' {swapped} _ Provider.mem{low}\n"
             f"    {head} (by decide +kernel)\n")

    # Cut the reversed order before either write, between them and after both.
    # At the middle cut the first slot is untouched and the second is usable.
    pending, bound = imports["entries"]
    seg, pos, _ = arrays.pointers.locate(library, bound["pc"], bound["size"])
    code += f"""
example : Pending [] bindings := (stages [] bindings (.refl _)).2
example : Installed binary Provider.binary [row1, row0] :=
  (stages [row1, row0] [] (.swap _ _ [])).1.imports.slots

def initialStore (prior : X86.Mem) :=
  Solver.EndToEnd.LinkedPointer.store (joined image Provider.image providerBias) prior
def midway (prior : X86.Mem) :=
  install (initialStore prior) (BitVec.ofNat 64 providerBias) [row1]

example (prior : X86.Mem) :
    Solver.Binary.decode (fetch (Solver.EndToEnd.LinkedBlock.mirror (midway prior))
      ((midway prior).readSize .q {bound['site']} + 5).toNat 1) = some (.user ⟨.ret, 1⟩) :=
  ((jointDecode (stages [row1] [row0] (.swap _ _ [])).1).imported prior [row1] (.refl _)
    row1 (by simp) Provider.seg{seg} match1 5 1 (by decide +kernel)).decode.trans (by decide +kernel)
example (prior : X86.Mem) :
    (midway prior).readSize .q {pending['site']} = (initialStore prior).readSize .q {pending['site']} :=
  (stages [row1] [row0] (.swap _ _ [])).2 (initialStore prior) _ row0 (by simp)
example (prior : X86.Mem) :
    Solver.Isa.Jit.Expansion.X64.fetch (midway prior)
      ((midway prior).readSize .q {bound['site']} + 0#64) {bound['size']} =
        {list(data[pos:pos + bound['size']])} :=
  ((stages [row1] [row0] (.swap _ _ [])).1.imports.fetch row1 (by simp)
    Provider.seg{seg} match1 prior [row1] (.refl _) 0 {bound['size']} (by decide +kernel)).trans
      (by decide +kernel)
example (prior : X86.Mem) :
    (layout arrayObject.addr destinations.length).load
      (Solver.EndToEnd.LinkedBlock.mirror (midway prior)) 2 = {targets[2]['addr']} :=
  ((stages [row1] [row0] (.swap _ _ [])).1.dispatch prior [row1] (.refl _) 2
    (by decide +kernel)).1.trans (by decide +kernel)
"""

    # Retry the bound slot before the other import is installed.
    code += f"""
def retried (prior : X86.Mem) :=
  install (initialStore prior) (BitVec.ofNat 64 providerBias) [row1, row1]

example (prior : X86.Mem) :
    (retried prior).readSize .q {pending['site']} = (initialStore prior).readSize .q {pending['site']} ∧
    Solver.Isa.Jit.Expansion.X64.fetch (retried prior)
      ((retried prior).readSize .q {bound['site']} + 0#64) {bound['size']} =
        {list(data[pos:pos + bound['size']])} := by
  have retry := retryFetch stages (done := [row1]) (todo := [row0]) (.swap _ _ [])
    (schedule := [row1, row1]) (by simp [Covers, List.subset_def])
  exact ⟨retry.pending (initialStore prior) _ row0 (by simp),
    (retry.fetch.imports.fetch row1 (by simp) Provider.seg{seg} match1 prior
      [row1, row1] (.refl _) 0 {bound['size']} (by decide +kernel)).trans (by decide +kernel)⟩
"""

    # Modify the last write to touch only the final, distinct destination.
    # The table itself is still separate, so the load check alone would pass.
    text = mapping(targets[-1])
    dst = arrays.literal(targets[-1])
    start = targets[-1]["addr"]
    end = start + targets[-1]["size"]
    for site, ok in [(start - 8, True), (start - 7, False), (end - 1, False), (end, True)]:
        code += f"example : separate arrayObject {site} = true := by decide +kernel\n"
        code += (f"example : checkCode {text} [{dst}] [row0, {{ row1 with site := {site} }}] "
                 f"= {str(ok).lower()} := by decide +kernel\n")
    code += (f"example : checkCode {text} destinations [row0, {{ row1 with site := {end - 1} }}] "
             "= false := by decide +kernel\n")
    code += (f"example : checkCode {{ {text} with len := {end - 1} - {text}.base }} "
             f"[{dst}] bindings = false := by decide +kernel\n")
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", "--stdin"],
                   input=code, text=True, cwd=ROOT, check=True)

    # Leave no room above the client. The original installation proof still applies.
    full = bytearray(elf.data)
    phoff, = struct.unpack_from("<Q", full, 32)
    stride, = struct.unpack_from("<H", full, 54)
    last = max(loads, key=lambda i: loads[i][0])
    struct.pack_into("<Q", full, phoff + stride * last + 40, 2**64 - loads[last][0])
    image.write_bytes(full)
    fallback, old = arrays.replay_with_imports(image, work, "choices", provider, work, ["left", "right"])
    assert "installed_fetch" not in fallback
    assert "partial_fetch" not in old
    assert "memory_preservation" not in old
    assert "rebased_fetch" not in fallback
    assert fallback["code_fetch"] == table["code_fetch"]
    assert old["installation"] == imports["installation"] and "code_fetch" not in old
    assert old["replay_stability"] == stability

    # Vary only the zero-fill tail of the highest client PT_LOAD, keeping
    # p_filesz fixed. An end exactly on a page boundary must report that page;
    # one byte past it must round to the next page for both fetch paths.
    base = bytearray(elf.data)
    highest = loads[last][0]
    filesz, = struct.unpack_from("<Q", base, phoff + stride * last + 32)
    page = fetch["provider_bias"]
    for tail, bias in ((0, page), (1, page + 4096)):
        changed = bytearray(base)
        memsz = page - highest + tail
        assert memsz > filesz
        struct.pack_into("<Q", changed, phoff + stride * last + 40, memsz)
        boundary = work / f"table_boundary_{tail}"
        boundary.write_bytes(changed)
        margs, _ = arrays.pointers.header(bytes(changed), boundary)
        assert arrays.load_end(bytes(changed), margs) == page + tail
        assert struct.unpack_from("<Q", changed, phoff + stride * last + 32) == (filesz,)
        btable, bimports = arrays.replay_with_imports(
            boundary, work, "choices", provider, work, ["left", "right"])
        assert bimports["code_fetch"]["provider_bias"] == bias, (tail, bimports["code_fetch"])
        assert btable["installed_fetch"]["provider_bias"] == bias, (tail, btable["installed_fetch"])
        assert bimports["code_fetch"]["theorem"] == "Solver.Certificate.LinkedArray.fetched"
        assert btable["installed_fetch"]["theorem"] == "Solver.Certificate.LinkedArray.jointFetch"
        assert btable["installed_fetch"]["tiers"] == btable["tiers"]
        assert btable["tiers"] == table["tiers"]
        assert btable["rebased_fetch"]["provider_biases"][0] == bias


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
