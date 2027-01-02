# `solver/` — Generic Formal Modeling, Solvers, and Kernel Checkers

Command: **`klean-solve`** (or **`klean solve`**).

This top-level component contains all reusable formal semantics, automatic solvers, abstract interpreters, relational equivalence checkers, hardware ISA discharge, generic WP tactics, and `AxiomGate`. Per [DECISIONS.md](../DECISIONS.md):

- **Owns**:
  - `solver/Solver/Flow.lean`, `solver/flow/{solve,cache,summary}.py` — Generic multi-resource Flow invariant solver and total Lean kernel checker.
  - `solver/Solver/Llvm/` — Total LLVM SSA memory/execution semantics, UB summaries, abstract interpretation, and relational equivalence (`old` vs `new`).
  - `solver/Solver/Isa/`, `solver/isa/discharge.py` — Hardware ISA discharge against `x86lean` (x86-64) and `LNSym` (ARM64).
  - `solver/Solver/Lifecycle/` — Generic parameterized concurrent/lifecycle protocol checker.
  - `solver/Solver/Tactics/` — Reusable automated proof/WP tactics (leveraging Lean 4.35 `grind`/`omega`, zero `native_decide`).
  - `solver/Solver/ThirdParty/` — Vendored permissive-license Lean 4 proof foundations (MIT `MoverLogic` rely-guarantee/reduction). The Apache-2.0 `EDSL` foundations (C23 atomic weak memory, x86-TSO, linearizability, ELF64 loader, word math) are a pinned external Lake dependency, imported as `EDSL.*`.
  - `solver/Solver/AxiomGate.lean` — Zero-trust kernel axiom audit (`propext`, `Classical.choice`, `Quot.sound` only).
- **Prohibited**: hand-written per-module/per-function target models, hardcoded project symbols, or `partial def` in verification checkers.

## CLI Usage

```bash
lake build klean-solve
.lake/build/bin/klean-solve --help
.lake/build/bin/klean-solve flow --work-dir <ir> --out <certs>
.lake/build/bin/klean-solve cache --work-dir <ir> --cache <db>
.lake/build/bin/klean-solve asm <sites.jsonl> --json <report.json>
```

## Direct call chain closure

```bash
klean-solve flow calls --work-dir <ir> --json calls.json
```

Each closed function reaches a return for all arguments of its declared
widths, and every direct call runs the body of another closed function of the
same program (`Solver.Llvm.Symbolic.Closed`). No contract or pack is
read. Pointer comparisons, `freeze` of a defined operand and scalar intrinsics
with no poison-producing operand are followed. The walk keeps the bits which may
be set in each register, so a wrap flag, `disjoint`, `nneg` or a variable shift
amount is accepted where those bits rule out poison. Loops, recursion, indirect or undefined calls, memory access,
assembly and operations which can trap or produce poison stay open. 
A program is one translation unit. `--link` also treats the snapshot as one
link image and imports the only non-local, non-replaceable definition of a
called name. A caller which would need two definitions of one name stays open.
The kernel does not check this binding, so functions which rely on it count as
`ConditionallyMachineVerified`, not `ClosedForProperty`. The result
is about emitted SSA, not linked bytes, and a call is one atomic step of the
SSA machine.

## Nested counter summaries

```bash
klean-solve flow resource --work-dir <ir> --pack counter.toml --out-dir <certs> \
    --json report.json [--root <entry>] [--flag-mask <bits>]
```

Pack `acquire`, `release` and `requires` actions become operations on one
nonnegative counter. Constant additions to a global counter declared by the
pack are weighted. The pack's `[flag_masks]` table declares, per bound
counter, the bits that hold flags rather than nesting, so an `andq`/`orq`
confined to those bits is no change; `--flag-mask` adds bits on the command
line. Each function receives an entry requirement, a peak and its
alternative net changes, so a release helper states what its caller must hold
instead of failing locally. [Compose](Solver/Resource/Compose.lean) checks the
call graph, including recursion, and
[verified](Solver/Resource/FlowLift.lean) lifts a function to any machine whose
call stack and counter follow the checked graph. That correspondence, indirect
calls, unmatched assembly and functions absent from the IR remain premises.
A function has no summary if its block heights do not stay finite, if it writes
the counter in another way, or if a callee has no summary.

The checked counter is a natural number.
[Word](Solver/Resource/Word.lean) carries the result to a wrapping word of any
width for one thread or an interleaving of threads, when the initial value plus
the checked peaks fits in that width.

[Nested](Solver/Resource/Nested.lean) lets handlers interrupt a function, and
each other, between any two steps. For handlers whose summary requires nothing
and has no nonzero net change, the interrupted function is in a state it also
reaches alone, and the counter grows by at most the active peaks. Which
functions a machine starts as handlers remains a premise.

## Structural relational replay

```bash
klean-solve equiv old.ll new.ll --pack pair.toml --json result.json
```

The pair manifest is declarative:

```toml
[equiv]
pairs = [["old_symbol", "new_symbol"]]
flow_pack = "resources.toml"
```

`flow_pack` resolves relative to the manifest and uses the existing Flow pack
schema. `--fn symbol` selects that symbol on both sides. Every selected pair
must pass a structural typed-function equality proof and two independent Flow
certificates with identical entry/exit resource states, each audited by `AxiomGate`. Missing symbols, unsupported
instructions, changed bodies and failed resource contracts return nonzero.
Proof input is generated in memory; no target-specific Lean files are needed.

The relational result is `Solver.Llvm.Equiv`: equal return-or-trap observations
for every argument list, initial runtime and fuel bound in the extracted
semantics. This first method supports integer signatures and instructions,
direct calls and ordinary control flow. It preserves SSA names and accepts
only definitionally equal bodies after replacing the function display names.
It does not establish absolute UB freedom, termination, memory-effect
refinement or concurrent livepatch transition safety. External calls use the
existing call-return oracle; resource effects come from the supplied Flow pack.
Missing call rules contribute no resource effects and remain outside that
projection's guarantee. Differing bodies can remain unproved even when their
behavior is equivalent.

## Callback and teardown protocols

`klean-solve protocol protocol.toml --ir input.ll` checks one translation unit.
An optional `protocol_pack = "protocol.toml"` under `[equiv]` adds the same
checks independently to both worlds of a relational replay. Relative paths
are resolved from the file declaring them. All certificates in the combined
result share one kernel replay and axiom audit.

```toml
flow_pack = "resources.toml"
[teardown]
function = "finish"
free = ["dispose", "*@object"]
[readers]
queue = { close = ["unpublish"], drain = ["join"] }
timer = { sync = ["stop_sync", "@timer"] }
[callbacks]
finish = ["rel:object"]
fill = ["acq:guard", "rel:guard"]
[buffers.fill]
"arg:0" = [8, 0, 8]
```

- Events match a direct callee and its complete argument list. `@x` denotes a
  global and `*@x` a direct load from that global. For each source, project
  straight-line teardown to close, drain, free. A synchronous operation
  supplies close and drain. The theorem permits unbounded reader counts and
  arbitrary entry and exit interleavings. It assumes successful closure,
  drain waiting for zero, and no reopening. Free itself has no guard.
- Callback arrays require the listed effects to occur in reachable blocks.
  Flow checks the resulting CFG on every path. An optional `[templates]`
  binds assembly kinds by exact template and operands. Other instructions
  without declared effects are neutral in this projection. The block bound
  uses a strictly decreasing rank on every edge and assumes calls and blocks
  complete. Scalar binary operations must satisfy `opSafeWide` for all inputs.
- Optional `[setup]` names an acyclic constructor. Its `acquire` table maps
  a direct call to `{ on = "zero", resource = "object" }`. Also supported
  are `nonnull` for nullable returns and `valid` for a combined null and
  unsigned high-sentinel rejection. The latter assumes an address-width
  integer cutoff and checks it against the Flow pack's `target.err_ptr_range`.
  Direct tests specialize successor states. Return phis resolve per path.
  A zero return transfers the teardown entry resources. Other returns must
  release everything. Path expansion is intended for small initializers.
- A buffer triple gives the available, initially written and exported byte
  counts. Arguments are zero-based. The projection assumes distinct live
  objects, stable global pointers and no implicit writes through callees.
  It checks direct entry-block integer reads and writes with constant byte
  offsets. Scalar stack slots start unwritten. The final check covers every
  exported byte, including padding. Conditional accesses and variable offsets
  are unsupported. The proof covers the projected accesses, with extraction,
  aliasing assumptions and primitive contracts in the trust base.
