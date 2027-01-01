# Verbatim Requirements & Architectural Directions (Explicit Allowlist)

This document records the project sponsor's verbatim technical, architectural, verification-scope, and governance directives for `eunomia-bpf/leancc` (formerly `eunomia-bpf/klean`), governed by an **explicit allowlist**.

## Explicit Allowlist Policy

- **Allowlisted (included verbatim below)**: Every technical, architectural, semantic, hardware-modeling, TCB, scale/performance, generalization, and repository-governance directive (`45` entries below), preserved word-for-word without paraphrasing.
- **Excluded from public Git by policy**: Operational chatter, internal infrastructure host/storage administration, account/credential management, and internal development-tooling references. Where a single entry mixed an operational clause with a core architectural directive (`#14`, `#54`, `#91`), only the exact verbatim architectural clause is included and marked `[clause-allowlisted]`.
- **Verification**: Every entry in this file is audited to contain zero internal tooling, credential, host, or personal-account identifiers.

## Allowlist Index

| Source ID | Timestamp (UTC) | Scope | Category |
| --- | --- | --- | --- |
| `K-005` | `2026-12-30T23:19:50Z` | `full-verbatim` | Architecture / Anti-Adhoc |
| `K-009` | `2026-12-31T00:05:07Z` | `full-verbatim` | ISA / Ecosystem (ubpf) |
| `K-010` | `2026-12-31T00:07:09Z` | `full-verbatim` | ISA Spec Requirement |
| `K-011` | `2026-12-31T00:07:32Z` | `full-verbatim` | Ecosystem Validation (ubpf) |
| `K-012` | `2026-12-31T00:07:40Z` | `full-verbatim` | Ecosystem Validation (ubpf) |
| `K-013` | `2026-12-31T00:07:48Z` | `full-verbatim` | Ecosystem Validation (ubpf) |
| `K-014` | `2026-12-31T00:30:05Z` | `clause-allowlisted` | C/ASM-to-Lean Correspondence |
| `K-015` | `2026-12-31T00:32:09Z` | `full-verbatim` | Dependency Architecture |
| `K-020` | `2026-12-31T03:40:36Z` | `full-verbatim` | Verification Landscape |
| `K-021` | `2026-12-31T03:43:40Z` | `full-verbatim` | Low-Friction Adoption |
| `K-022` | `2026-12-31T03:50:54Z` | `full-verbatim` | CI-First Zero-Maintenance Design |
| `K-023` | `2026-12-31T03:52:12Z` | `full-verbatim` | Zero Checked-In Extraction |
| `K-024` | `2026-12-31T03:53:01Z` | `full-verbatim` | Strict Source-Proof Sync |
| `K-028` | `2026-12-31T04:21:25Z` | `full-verbatim` | Frontend & Semantics (CompCert) |
| `K-039` | `2026-12-31T04:55:54Z` | `full-verbatim` | Primary Thesis: Whole Linux Kernel |
| `K-040` | `2026-12-31T04:59:09Z` | `full-verbatim` | Frontend & Semantics (CompCert) |
| `K-041` | `2026-12-31T05:00:00Z` | `full-verbatim` | C/ASM Frontend & Extraction |
| `K-042` | `2026-12-31T05:09:02Z` | `full-verbatim` | Clang -> LLVM IR SSA -> Lean 4 |
| `K-043` | `2026-12-31T05:11:04Z` | `full-verbatim` | Verification Properties |
| `K-044` | `2026-12-31T05:12:18Z` | `full-verbatim` | Linux Mainline Minimal Boot |
| `K-046` | `2026-12-31T05:14:30Z` | `full-verbatim` | Arbitrary Kernel .config |
| `K-054` | `2026-12-31T12:09:21Z` | `clause-allowlisted` | Repository Layout (No Submodule) |
| `K-057` | `2026-12-31T12:50:01Z` | `full-verbatim` | Use Cases (.ko / Livepatch) |
| `K-058` | `2026-12-31T12:50:53Z` | `full-verbatim` | Real Public Hardware ISA Specs |
| `K-060` | `2026-12-31T12:52:16Z` | `full-verbatim` | Real ISA Integration (x86lean / LNSym) |
| `K-063` | `2026-12-31T13:03:32Z` | `full-verbatim` | Generic Automatic Engine (Non-Linux C/ubpf) |
| `K-064` | `2026-12-31T20:24:18Z` | `full-verbatim` | Generic Modeling & Solvers (No Hand-Written) |
| `K-065` | `2026-12-31T20:30:27Z` | `full-verbatim` | Ban Hand-Written Models in DECISIONS.md |
| `K-066` | `2026-12-31T20:31:13Z` | `full-verbatim` | Two Commands / Two Top-Level Directories |
| `K-068` | `2026-12-31T20:33:53Z` | `full-verbatim` | Verification Scope |
| `K-069` | `2026-12-31T20:57:58Z` | `full-verbatim` | Frozen STORY.md & DESIGN.md |
| `K-072` | `2026-12-31T21:14:37Z` | `full-verbatim` | Use Case: eBPF-Grade .ko Guarantees |
| `K-073` | `2026-12-31T21:16:40Z` | `full-verbatim` | No Static allowed_calls Allowlist |
| `K-074` | `2026-12-31T21:26:49Z` | `full-verbatim` | Whole-Linux Primary vs .ko Use Case |
| `K-075` | `2026-12-31T21:27:08Z` | `full-verbatim` | Primary Thesis: Whole Linux Kernel |
| `K-077` | `2026-12-31T21:29:08Z` | `full-verbatim` | Extensible Semantic Guarantees & Honest TCB |
| `K-078` | `2026-12-31T21:29:23Z` | `full-verbatim` | Confirmed Bug Fixes in patches/ |
| `K-080` | `2026-12-31T21:32:48Z` | `full-verbatim` | End-to-End Requirement |
| `K-081` | `2026-12-31T21:33:53Z` | `full-verbatim` | Explicit Monotonically Shrinking TCB Ledger |
| `K-082` | `2026-12-31T21:34:06Z` | `full-verbatim` | End-to-End Scale & Speed |
| `K-088` | `2026-12-31T21:59:12Z` | `full-verbatim` | Zero Kernel-Specific Code/Struct Coupling |
| `K-091` | `2026-12-31T22:20:45Z` | `clause-allowlisted` | Unified Semantics & First-Class Hardware Interaction |
| `K-098` | `2026-12-31T22:51:25Z` | `full-verbatim` | End-to-End Properties, Real Codebase & Done Definition |
| `K-101` | `2026-12-31T22:53:01Z` | `full-verbatim` | Beyond Linux & Lossless Verbatim Record |
| `K-102` | `2026-12-31T23:01:40Z` | `full-verbatim` | Explicit Allowlist for Verbatim Commits |

---

## Verbatim Entries

### `K-005` — Architecture / Anti-Adhoc (`2026-12-30T23:19:50Z`)

```text
不要 adhoc 的做?
```

### `K-009` — ISA / Ecosystem (ubpf) (`2026-12-31T00:05:07Z`)

```text
klean 能不能也给 ubpf 用? 怎么用? klean 是不是也要注意和 native asm 的 spec 结合?
```

### `K-010` — ISA Spec Requirement (`2026-12-31T00:07:09Z`)

```text
必须用 x86lean / riscv-lean / ARM64 Lean spec 你看看怎么结合
```

### `K-011` — Ecosystem Validation (ubpf) (`2026-12-31T00:07:32Z`)

```text
ubpf 也需要一个新的 PR 做完整的 lean 形式化验证
```

### `K-012` — Ecosystem Validation (ubpf) (`2026-12-31T00:07:40Z`)

```text
draft PR
```

### `K-013` — Ecosystem Validation (ubpf) (`2026-12-31T00:07:48Z`)

```text
看看能不能和 klean 接入进去?
```

### `K-014` — C/ASM-to-Lean Correspondence (`2026-12-31T00:30:05Z`) *(clause-allowlisted)*

```text
现在就用 klean? ubpf 的 veriofy 目标是啥? 如何确保自动对应 C/asm 和 lean?
```

### `K-015` — Dependency Architecture (`2026-12-31T00:32:09Z`)

```text
你觉得是 third_party/proofcert/verifier 作为 submodule 还是啥样好? 说说?
```

### `K-020` — Verification Landscape (`2026-12-31T03:40:36Z`)

```text
bpftime 和 linux 内核现在形式化验证怎么做的? 说说?
```

### `K-021` — Low-Friction Adoption (`2026-12-31T03:43:40Z`)

```text
怎么设计接入阻力很小? 说说?
```

### `K-022` — CI-First Zero-Maintenance Design (`2026-12-31T03:50:54Z`)

```text
klean 怎么设计比较好? 能不能感觉是一种 CI 的形态, 减少仓库里面要维护的东西?
```

### `K-023` — Zero Checked-In Extraction (`2026-12-31T03:52:12Z`)

```text
bpftime 抽取的要不要也放外面?
```

### `K-024` — Strict Source-Proof Sync (`2026-12-31T03:53:01Z`)

```text
但原证明因源码改动不再匹配 任何情况下都不应该 和源码不匹配吧?
```

### `K-028` — Frontend & Semantics (CompCert) (`2026-12-31T04:21:25Z`)

```text
CompCert 和我们想做的是啥?
```

### `K-039` — Primary Thesis: Whole Linux Kernel (`2026-12-31T04:55:54Z`)

```text
我觉得大一点? 现在要 aim 的是, 类似 ebpfos 这样, 能不能用 klean 完整给 linux kernel 建模?
```

### `K-040` — Frontend & Semantics (CompCert) (`2026-12-31T04:59:09Z`)

```text
CompCert 一定要用吗? 真的这个最好吗? 说说?
```

### `K-041` — C/ASM Frontend & Extraction (`2026-12-31T05:00:00Z`)

```text
在 klean 前端加一层基于 Clang AST / 轻量 CIL 风格 desugaring（或扩展 csyntax2sexp-rs），把 GNU 语句表达式、typeof 规范化成标准 C 语法，把内联汇编自动隔离成带输入/输出/clobber 签名的显式 EnvSpec.Asm 调用（和 ebpfos 处理 inline asm/helper 的策略同构）。先把 Linux 01-minimal（22K 函数）的抽取率从 0 推到 95%+，整个盘子就活了。你觉得复用好还是直接自己写好? 想想?
```

### `K-042` — Clang -> LLVM IR SSA -> Lean 4 (`2026-12-31T05:09:02Z`)

```text
Clang → LLVM IR SSA → Lean 4（零 Mathlib）和直接写 C 得你觉得怎样最好? 说说?
```

### `K-043` — Verification Properties (`2026-12-31T05:11:04Z`)

```text
我们能证明啥? 想想?
```

### `K-044` — Linux Mainline Minimal Boot (`2026-12-31T05:12:18Z`)

```text
好, 这个方向去做; 用最新的内核做? 先从 minimal 以及能 boot 开始? 去做.
```

### `K-046` — Arbitrary Kernel .config (`2026-12-31T05:14:30Z`)

```text
要做到对整个 linux 内核任意 config 都能做到?
```

### `K-054` — Repository Layout (No Submodule) (`2026-12-31T12:09:21Z`) *(clause-allowlisted)*

```text
linux 作为submodule 放进 klean usecase还是？
```

### `K-057` — Use Cases (.ko / Livepatch) (`2026-12-31T12:50:01Z`)

```text
你觉得找 bug 是核心吗？不一定吧？比如说能不能证明任何 kernel。module / live pacth 的一系列东西，还有啥没人做过的可能性？
```

### `K-058` — Real Public Hardware ISA Specs (`2026-12-31T12:50:53Z`)

```text
asm 是怎么接入的，是真实硬件的公开 spec嘛
```

### `K-060` — Real ISA Integration (x86lean / LNSym) (`2026-12-31T12:52:16Z`)

```text
目前还没有接到 x86lean / LNSym，只走完了前半步 立刻修？
```

### `K-063` — Generic Automatic Engine (Non-Linux C/ubpf) (`2026-12-31T13:03:32Z`)

```text
要的是尽可能通用的自动的引擎而不是 adhoc 的？比如对 ubpf 啥的也都有用，对别的许多 c 库也是？
```

### `K-064` — Generic Modeling & Solvers (No Hand-Written) (`2026-12-31T20:24:18Z`)

```text
要通用的建模和求解器而不是手写吧？
```

### `K-065` — Ban Hand-Written Models in DECISIONS.md (`2026-12-31T20:30:27Z`)

```text
已经滑向手写的（必须收回来） 现在立刻马上删掉并且写进仓库 decision.md 等等文件 禁止
```

### `K-066` — Two Commands / Two Top-Level Directories (`2026-12-31T20:31:13Z`)

```text
提取器和求解器分开两个命令，两个顶层文件夹对吧
```

### `K-068` — Verification Scope (`2026-12-31T20:33:53Z`)

```text
我们要证明啥？
```

### `K-069` — Frozen STORY.md & DESIGN.md (`2026-12-31T20:57:58Z`)

```text
现在进度，还差多少？story.md和设计 有整理并且冻结吗
```

### `K-072` — Use Case: eBPF-Grade .ko Guarantees (`2026-12-31T21:14:37Z`)

```text
不止吧，我们是不是可以给内核模块提供 ebpf 类似的许多保证？
```

### `K-073` — No Static allowed_calls Allowlist (`2026-12-31T21:16:40Z`)

```text
allowed_calls API 白名单隔离 我觉得不够好。别的可以做
```

### `K-074` — Whole-Linux Primary vs .ko Use Case (`2026-12-31T21:26:49Z`)

```text
：把“给未修改的普通 C .ko 内核模块（及通用 C/JIT）提供 eBPF 级安全保证，且无需 eBPF 语法阉割、无需重写 Rust、无需内核态 2.5 万行未验证 C verifier”立为头号主线，明确列出 6 条语义保证（锁/RCU/引用计数与禁原子休眠、内存边界/判空/栈初始化、算术与移位无 UB、回调/中断路径有界终止、任意 N 线程生命周期与卸载无 UAF、真实硬件 ISA 与补丁关系等价）以及诚实的 TCB 边界（硬件 DMA、外部内核原语假设、弱内存序）。不是头号主线，只是usecase
```

### `K-075` — Primary Thesis: Whole Linux Kernel (`2026-12-31T21:27:08Z`)

```text
主线一直是形式化建模和验证整个 linux 内核
```

### `K-077` — Extensible Semantic Guarantees & Honest TCB (`2026-12-31T21:29:08Z`)

```text
落地 6 类通用语义保证与诚实 TCB 边界；尽可能多吧？
```

### `K-078` — Confirmed Bug Fixes in patches/ (`2026-12-31T21:29:23Z`)

```text
发现的代码问题是不是维护一个 patches 目录？
```

### `K-080` — End-to-End Requirement (`2026-12-31T21:32:48Z`)

```text
我觉得必须端到端。你的做法和这些有啥不同，要不要复用，还有啥有价值的可以搜索
```

### `K-081` — Explicit Monotonically Shrinking TCB Ledger (`2026-12-31T21:33:53Z`)

```text
显式、诚实、单调收缩的底层 TCB 账本：顶层定理明确列出路径最底端还剩几个未证的硬件/特权原语（PrivAsmTCB + 叶子内核函数），绝不藏假设 尽可能减少
```

### `K-082` — End-to-End Scale & Speed (`2026-12-31T21:34:06Z`)

```text
你看看端到端必须大得多而且尽可能快
```

### `K-088` — Zero Kernel-Specific Code/Struct Coupling (`2026-12-31T21:59:12Z`)

```text
是不是要也尽可能减少和内核特定代码数据结构的耦合
```

### `K-091` — Unified Semantics & First-Class Hardware Interaction (`2026-12-31T22:20:45Z`) *(clause-allowlisted)*

```text
而且是不是不应该许多批次割裂的引擎？包括硬件交互机制也得建模
```

### `K-098` — End-to-End Properties, Real Codebase & Done Definition (`2026-12-31T22:51:25Z`)

```text
我说我们端到端要保证什么性质？我们端到端能证明什么？这些东西能不能你再跟我说一遍？我们必须完整覆盖这些东西对不对？然后不是 ad hoc 地去做，然后我们要在一个怎样的真实代码库上跑通？跑通的定义是什么？
```

### `K-101` — Beyond Linux & Lossless Verbatim Record (`2026-12-31T22:53:01Z`)

```text
我们做好是不是除了 Linux 别的也可以做？我的是不是所有原话都必须原封不动地记下来记到这个 report 里面去，不能有任何一条缺失？
```

### `K-102` — Explicit Allowlist for Verbatim Commits (`2026-12-31T23:01:40Z`)

```text
这个仓库包括 research 仓库的这个是可以提交的，每个地方原话提交都是要有明确的白名单，包括这个仓库和另外一个现在的 link for agent 的那个也都得全部提交上去。
```

### `K-103` — C++, Self-Bootstrapping & General OS/Hardware/LLVM Prover (`2026-12-31T23:23:46Z`)

```text
我们后续能不能验证 C++ 代码？就是一些复杂的 C++ 程序，用这个东西来实现自举。我们本质上是对操作系统行为，就是硬件行为、C++ 代码或者一些 LLVM 编译的东西的一个证明器吗？自动化建模的证明器。
```

### `K-104` — Project Naming & Impact (`2026-12-31T23:34:57Z`)

```text
你觉得这个名字好不好？有没有类似的概念，怎样才能做一个宣传起来非常大的新闻？
```

### `K-105` — Considering Renaming (`2026-12-31T23:35:06Z`)

```text
我的意思就是让名字改成别的会不会更好一些？比如说 Lingshi。
```

### `K-106` — Proposed Name: Leancc (`2026-12-31T23:52:46Z`)

```text
Leancc
```

### `K-107` — Entire Bootable Kernel Scope (`2026-12-31T23:53:22Z`)

```text
什么叫做一个全链路？我们说的是整个 kernel，整个能 boot 起来的 kernel。
```

### `K-108` — Reject Conservative Framing (`2026-12-31T23:53:39Z`)

```text
现在的这个新闻现在都变得不算新闻了，你这个差不多太保守了。
```

### `K-109` — Confirm Rename to Leancc (`2026-12-31T23:53:51Z`)

```text
那就改名。
```

### `K-110` — Multiple Patches in `patches/` (`2026-12-31T23:54:08Z`)

```text
然后我们的 patch 是可以写好多个，自己放在 patch 目录里面是不是？
```

### `K-111` — Keep Kernel Under `usecases/` in the Same Repo for Now (`2026-12-31T23:54:41Z`)

```text
然后我觉得 Leancc 和 kernel 这个是不是要不要分开 repo 还是先放在一起后面再考虑分开？我觉得先放在一起吧，放在 use case 里面。
```

### `K-112` — Verbatim Fidelity, Complete Execution, Zero Ad Hoc & Massively Scalable Core Verification Kernel (`2026-12-31T23:55:23Z`)

```text
我说的原话都记进去吗？不要任何地方给我偷偷加戏，我要的是完整的、百分之百尽可能做到的，不要做任何 ad hoc 的事情。然后我们也要尽可能有这个能大规模推广的这个核心的验证 kernel。
```

### `K-113` — Ban Ad Hoc in Leancc & Minimize Manual Ad Hoc in Downstream Consumers (`2027-01-01T02:37:27Z`)

```text
ubpf 也减少手动 adhoc 写？leancc 也是禁止 adhoc
```

### K-114 — Direct Generic Proof of uBPF via Leancc + bpflean + x86lean (2027-01-01T02:42:12Z)

```text
lean cc 加上bpflean 加上x86lean 以外能不能非常简单就能直接证明ubpf 的正确性
```

### K-115 — Delete Manual Proofs in uBPF & Build Generic Capabilities in Leancc (2027-01-01T02:47:26Z)

```text
对，删掉 ubpf 手写，去补充通用能力
```

### K-116 — CI-First Resilience Across Code Changes Without Rewriting Proofs (2027-01-01T02:47:56Z)

```text
搭好 ci，尽可能之后变更代码也不需要重写证明
```

### `K-117` — Minimal Generic Architecture Equation (`2027-01-01T03:14:13Z`)

```text
是不是 leancc + x86lean  加上 machine model？还有啥，比如说几百行内核的我们想证明啥的声明，其他够了，都是通用的？
```

### `K-118` — Whole-Kernel End-to-End Scope (All Components, Zero Hacks) (`2027-01-01T04:59:48Z`)

```text
半小时看一次，不是为什么两小时都没有任何进度汇报。现在进展怎么样了？我们这个目标是什么？如何构建起端到端的这个 Linux 的证明？我不是说只要一条路径，我要所有东西，而且绝对不能写任何额外的 hack 的东西，去检查一下。
```

### `K-119` — Reuse Compatible Permissive-License Proof Libraries with License Headers (`2027-01-01T05:38:30Z`)

```text
你也可以看看有什么能复用的代码，就是别人已经做过的一部分证明代码，可以进一步搜索一下。只要 license 不冲突，可以把它的代码直接复制进来，当然 license 头要加上，就是我们直接开始继续，就是可以节省一些我们的精力。可以找找。
```

### `K-120` — Copy Compatible Proofs Directly Without Delay (`2027-01-01T05:39:25Z`)

```text
不需要 search patch，直接复制进来就好了。
```

### `K-121` — Complete Open-Source Licenses, `AGENTS.md`, and READMEs for Community Contributions (`2027-01-01T05:51:22Z`)

```text
包括让社区贡献的主管的 LICENSE 也要写好，包括 AGENT.md，包括各种 LICENSE，各种 README 什么的都要写好。
```

### `K-122` — Model the Hardware Execution Environment (`2027-01-01T06:16:44Z`)

```text
所以你硬件是不是也要建模关于你的执行环境？
```

### `K-123` — Pre-Compiled Primitives and Compositional Reduction (`2027-01-01T06:17:04Z`)

```text
感觉最好能抽出来一些pre-compiled了的原语或者模块什么的，这样的话你把用户程序只要规约成一些已被证明的模块或原语的组合就好了？现在是这样的吗
```

### `K-124` — Layered Verified Trust Stack: Linux Kernel + `libc` -> Verified Ecosystem Tools (`2027-01-01T06:17:40Z`)

```text
我们验证了 Linux 内核，然后我们再验证 libc，是不是在下面就可以构建出很多很多被完整形式化验证的工具？
```

### `K-125` — Keep `DESIGN.md` and `STORY.md` Synchronized (`2027-01-01T06:19:35Z`)

```text
我们的设计文档啥的，和 storage 是不是也要更新？
```

### `K-126` — Headline Focus: Bootable Linux + End-to-End + Autonomy (`2027-01-01T06:26:25Z`)

```text
我觉得重点不是这个，就是我们重点只有三和四，就是可启动 Linux + 端到端 + 自治。
```

### `K-127` — Top Priority: Whole-Build Coverage, Automatic Uplift & Automatic Proof (`2027-01-01T06:26:37Z`)

```text
重点是不是覆盖率和这个自动的 uplift 和证明是最优先的？
```

### `K-128` — Arbitrary Input -> Automated End-to-End Behavioral Proof (`2027-01-01T06:27:06Z`)

```text
有了这个自动化，我们就可以任意证明，我给出一个东西之后会发生什么。
```
