> See [DECISIONS.md](../DECISIONS.md) for the hard separation between `extractor/` (`klean-extract`) and `solver/` (`klean-solve`) and the prohibition on hand-written per-target models.

# Architecture

## Layers

1. **Ingest** — unmodified C (`compile_commands.json` or standalone) exported via
   `csyntax2sexp-rs`.
2. **Data-plane** — ProofCert `CsemDirect`/WP proofs for memory safety and
   functional bounds/refcount/ringbuffer helpers.
3. **Control-plane** — `Klean/Lifecycle.lean` arbitrary-N interleaving model
   (alloc, attach, lookup, detach, rcu_free) proving no UAF, dangling ref,
   leaked active hook.
4. **Spec bridge** — `EnvSpec` standard library with explicit `verified` /
   `assumed` provenance.
5. **CLI** — `klean onboard | lock-specs | check | evolve | repair` over
   in-repo `.klean/` proof bundles, dependency-hash incremental cache,
   `Specs.lean` tamper check against `origin/main`.
6. **Falsification first** — L1 compiled-C harness attacks real compiled C and
   emits a runnable C reproducer before Lean runs.

## CLI bundle layout

`.klean/` holds `Specs.lean` (locked statements), `Proofs.lean` (imported
proofs), `AxiomCheck.lean` and `manifest.json` (FNV-1a hashes of specs,
proofs and dependencies, plus `checks` and `harnesses`). `klean lock-specs`
records the `Specs.lean` hash; `klean check` fails on a tampered spec or stale
dependency hash and compares the locked hash with `origin/main:.klean/Specs.lean`
when available; `klean evolve` refreshes proof/dependency hashes and rebuilds;
`klean repair` runs only the compiled-C harnesses and leaves the reproducer.

## Inline assembly and emitted instructions

Import `Klean.Isa` to use the checked contracts. Extraction can import just
`EnvSpec.Asm` for `Asm.Site` and `Asm.Key`. A key includes the source file,
function and complete site, including the target triple, location, constraints,
clobbers and typed operands. The previous text-only lookup and synthetic
register file have been removed.

An `EnvSpec.AsmEnv` pairs reviewed keys with proof-bearing contracts.
`classify key .sequential` produces one of three results.

| Result | Meaning |
| --- | --- |
| `CompilerBarrier` | An empty side-effecting statement with a memory clobber, no operands or outputs, and no control transfer. Both ISAs execute zero instructions. |
| `IsaDischarged c` | An exact binding on the matching architecture supplies the checked whole-state effect in `c`. |
| `PrivAsmTCB reason` | The obligation remains with the caller. This includes privileged instructions, fences, unsupported targets, control transfers and missing bindings. |

`AsmEnv.obligations` lists every trusted or unresolved occurrence in input
order. `AsmEnv.mem_obligations` proves both directions of the correspondence
with classification. Review each entry. An unresolved entry is a gap in
coverage. Selecting `.x86TSO` keeps multicore ordering outside the sequential
proof even when a LOCK instruction has a checked single-core effect.

For an emitter, use `Klean.Isa.IsaDischarge.x86` directly on decoded
`X86.Instr` lists. It proves the exact effect for every running `X86.Cpu`
and rules out a halted result. The GS lemmas use a segment base plus an
extended displacement. LOCK examples use register-indirect addressing.
XADD requires separate base and source registers because x86lean computes the
store address after writing the source register. The bit tests and scans
cover 64-bit register operands. `x86_append` composes sequential proofs.

`IsaDischarge.arm64` takes the exact 32-bit word, checks decoding and proves
error-free execution on every error-free input. `arm64_step` connects the
effect to `stepi` when the PC fetches that word. The examples cover NOP, ADD,
EOR, REV, LDR and STR. The unsupported YIELD hint has a rejection proof.

The binding from a C or LLVM site to instructions is a trust input. Review
register allocation, constraints, relocations, x86 decoding and lengths
against the actual build. A proof of instruction execution does not establish
compiler correctness, C memory safety or the surrounding calling convention.

After `lake build`, run `bash examples/asm/test.sh`. It compiles the same C
source for x86-64 and AArch64, streams LLVM sites to Lean, verifies both
byte-swap bindings and checks the two expected fence obligations. The test
also exercises stale keys, mismatched architectures and missing clobbers.
The default library build and the CI AxiomSelftest target audit the reusable
instruction and classification theorems.
