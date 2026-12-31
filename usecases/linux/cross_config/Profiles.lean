namespace LinuxProfiles

/-- Selected effective settings of the pinned x86 tinyconfig builds. -/
structure Profile where
  name : String
  rt : Bool := false
  smp : Bool := true
  syscall : Bool := true
  bpf : Bool := true
  net : Bool := false
  filter : Bool := false
  ext4 : Bool := false
  debugVM : Bool := false
  debugSpin : Bool := false
  cpus : Nat := 2

def pinned : List Profile :=
  let up : Profile := { name := "up", smp := false, debugSpin := true, cpus := 1 }
  let noBpf : Profile := { name := "no-bpf", syscall := false, bpf := false }
  let upNoBpf := { up with name := "up-no-bpf", syscall := false, bpf := false }
  [{ name := "minimal-boot" },
   { name := "bpf-seccomp-net", net := true, filter := true },
   { name := "fs-mm-debug", ext4 := true, debugVM := true },
   { name := "smp", cpus := 8 },
   up, { name := "preempt-rt", rt := true }, noBpf,
   { up with name := "up-preempt-rt", rt := true }, upNoBpf,
   { noBpf with name := "preempt-rt-no-bpf", rt := true },
   { upNoBpf with name := "up-preempt-rt-no-bpf", rt := true }]

/-- Bind every named configuration to its evidence, including distinct
profiles that project to the same three flags. List equality also checks
multiplicity and the baseline used for the deltas. -/
def samples {α : Type} (expected : Bool → Bool → Bool → α) :=
  pinned.map fun p => (p, (p.rt, p.smp, p.syscall, expected p.rt p.smp p.syscall))

end LinuxProfiles
