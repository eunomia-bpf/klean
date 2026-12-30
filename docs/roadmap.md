# Roadmap

- **M1** General C MVP: scaffold, proofcert submodule, AxiomGate + vacuity
  checker, EnvSpec (POSIX, Linux kernel), klean CLI, dual-mode verification
  proof-of-concept, L1 compiled-C falsification harness.
- **M2** Linux BPF runtime TCB showcase: `bpf_ringbuf`, `bpf_dynptr`,
  `map_in_map` + `bpf_wq`, `bpf_trampoline` lifecycle; 2026 UAF CVE classes.
- **M3** Ecosystem bridge: `eunomia-bpf/bpflean` oracle contracts plus a second
  non-kernel C repository (`Klean/BpfLean.lean` bridges the `Oracle` service
  contract; `c/lib/hex.c` is the standalone non-kernel proof example).
