import Solver.EndToEnd.SyscallEntry

/-! Between traps, fetch user instructions through the executing CPU's
effective translations. As in the stub machine, data operands use the
ISA's virtual store. Its writes are not writes to physical RAM. -/
namespace Solver.EndToEnd.UserSegment
open Solver.Core Solver.Machine Solver.Machine.Privilege
open TranslatedBlock (tlb)
open LinkedBlock (cpu)

def machine (p : Platform) (space : Space) (i : CpuId) (cuts : List Binary.Slice) :
    MachineSemantics (LinkedBlock.platform p) where
  step s l t := ∃ op : _root_.X86.Instr,
    SyscallEntry.select space (tlb s i) cuts s.memory (cpu s i).rip.toNat (.user op) ∧
    (cpu s i).stopped = false ∧ l = .tau ∧
    t = replaceCpu s i { s.cpus i with
      arch := Arch.X86.retire (s.cpus i).arch (_root_.X86.step op (cpu s i)) }

variable {p : Platform} {space : Space} {i : CpuId} {cuts : List Binary.Slice}

def frame (i : CpuId) (s : LinkedBlock.State p) :=
  (s.memory, tlb s i, (s.cpus i).arch.mode, ((s.cpus i).arch.read .efer)[0])

theorem frame_step {s t : LinkedBlock.State p} {l : Label}
    (step : (machine p space i cuts).step s l t) : frame i t = frame i s := by
  obtain ⟨_, _, _, _, rfl⟩ := step
  unfold frame tlb
  simp only [replaceCpu, ↓reduceIte]
  rfl

def contract (i : CpuId) (s : LinkedBlock.State p) : Contract (LinkedBlock.platform p) where
  pre t := frame i t = frame i s
  post t := frame i t = frame i s
  rely _ _ := True
  guarantee a b := frame i b = frame i a
  traceSafe tr := ∀ l ∈ tr, l = .tau

theorem verified (space : Space) (i : CpuId) (cuts : List Binary.Slice) (s : LinkedBlock.State p) :
    ContractSatisfied (machine p space i cuts) s (contract i s) := by
  refine ⟨rfl, fun _ _ _ _ h => frame_step h, ?_, ?_⟩
  · exact View.frameLift_sound (M := machine p space i cuts) (frame (p := p) i) (fun _ _ _ => False)
      (fun _ _ _ h => .inl (frame_step h)) (init := s) (Inv := fun f => f = frame i s)
      rfl (fun _ _ _ _ h => h.elim)
  · intro tr t path
    change ∀ l ∈ tr, l = .tau
    induction path with
    | refl => simp
    | step h _ ih =>
      obtain ⟨_, _, _, rfl, _⟩ := h
      simpa using ih

/-- Forget the user-only restriction and replay with the starting TLB.
No stack or register values are supplied by the simulation. -/
def simulation (p : Platform) (space : Space) (i : CpuId) (cuts : List Binary.Slice) (cache : Tlb) :
    ForwardSim (machine p space i cuts) (SyscallEntry.stubMachine p space cache cuts) some where
  rel s t := s = t ∧ tlb s i = cache
  sim := by
    rintro s l t _ ⟨rfl, rfl⟩ h
    have same := congrArg (fun f => f.2.1) (frame_step h)
    obtain ⟨op, hit, live, rfl, rfl⟩ := h
    exact ⟨_, Steps.single ⟨i, .user op, hit, ⟨live, by simp⟩, rfl, rfl⟩, rfl, same⟩

theorem replay {s t : LinkedBlock.State p} {tr : Trace}
    (path : Steps (machine p space i cuts) s tr t) :
    Steps (SyscallEntry.stubMachine p space (tlb s i) cuts) s tr t ∧
    t.memory = s.memory ∧ tlb t i = tlb s i ∧
    (t.cpus i).arch.mode = (s.cpus i).arch.mode ∧
    ((t.cpus i).arch.read .efer)[0] = ((s.cpus i).arch.read .efer)[0] := by
  obtain ⟨_, run, rfl, _⟩ := Binary.replay_steps (simulation p space i cuts (tlb s i))
    path (s₂ := s) ⟨rfl, rfl⟩
  have kept : frame i t = frame i s := (verified space i cuts s).reachPost t ⟨tr, path⟩
  exact ⟨run, by simpa only [frame, Prod.mk.injEq] using kept⟩

/-- The user machine cannot program the syscall target or replace the
proposed kernel instruction boundaries. -/
theorem handler {s t : LinkedBlock.State p} {tr : Trace}
    (path : Steps (machine p space i cuts) s tr t) :
    (t.cpus i).arch.read .lstar = (s.cpus i).arch.read .lstar ∧
    LinkedBlock.code t i = LinkedBlock.code s i := by
  induction path with
  | refl => exact ⟨rfl, rfl⟩
  | step first _ ih =>
    obtain ⟨_, _, _, _, rfl⟩ := first
    simp only [LinkedBlock.code, replaceCpu, ↓reduceIte] at ih ⊢
    exact ih

theorem return_cache {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    (step : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u) :
    tlb u i = tlb w i := by
  obtain ⟨_, _, j, c, ⟨op, ⟨rfl, rfl⟩, _, exec⟩, rfl⟩ := step
  have state := congrArg Prod.snd exec
  change { w.cpus j with arch := Arch.X86.sysret (w.cpus j).arch } = c at state
  subst c
  funext v
  simp [tlb, replaceCpu]

/-- Construct the actual pre-trap path, including any virtual stack
accesses. Each proposed move must be fetched again at its running PC. -/
theorem shuffle {g : Binary.Graph} (lifted : Binary.lift cuts = some g)
    (ms : List Binary.Stub.Move) {a : Arch.X86.State}
    (chain : Binary.chain a.isa.rip (Binary.Stub.entry ms) ⊆ g)
    {s : LinkedBlock.State p} (start : (s.cpus i).arch = a)
    (live : a.isa.stopped = false)
    (bound : SyscallEntry.BoundText space (tlb s i) s.memory cuts) :
    ∃ t, Steps (machine p space i cuts) s (List.replicate ms.length .tau) t ∧
      (t.cpus i).arch = Binary.Stub.shuffle ms a := by
  induction ms generalizing a s with
  | nil => exact ⟨s, .refl _, start⟩
  | cons m ms ih =>
    have hit : (a.isa.rip.toNat, m.insn) ∈ g :=
      chain (by simp [Binary.Stub.entry, Binary.chain])
    obtain ⟨x, hx, pc, dec⟩ := (Binary.lift_exact lifted _ _).mp hit
    obtain ⟨pa, maps, bytes⟩ := bound x hx
    obtain ⟨last, got⟩ := TranslatedBlock.read_mapped s.memory maps
    rw [bytes, pc] at got
    let u := replaceCpu s i { s.cpus i with arch := m.apply a }
    have one : (machine p space i cuts).step s .tau u := by
      have effect := m.correct i a live
      cases op : m.insn with
      | trap => simp [Binary.Stub.Move.insn] at op
      | user inst =>
        rw [op] at effect dec
        refine ⟨inst, ?_, ?_, rfl, ?_⟩
        · unfold cpu
          rw [start]
          exact ⟨x, hx, pc, x.bytes, last, got, dec⟩
        · unfold cpu
          rw [start]
          exact live
        · have eq := congrArg Prod.snd effect
          change Arch.X86.retire a (_root_.X86.step inst a.isa) = m.apply a at eq
          simp only [u, cpu, start, eq]
    have cache := congrArg (fun f => f.2.1) (frame_step one)
    change tlb u i = tlb s i at cache
    obtain ⟨t, path, result⟩ := ih (a := m.apply a) (s := u)
      (by unfold Binary.Stub.Move.apply; cases m.action <;>
            exact fun _ h => chain (List.mem_cons_of_mem _ h))
      (by simp [u, replaceCpu]; rfl)
      (by unfold Binary.Stub.Move.apply; cases m.action <;> exact live)
      (by rw [cache]; exact bound)
    rw [List.length_cons, List.replicate_succ]
    exact ⟨t, .step one path, result⟩

theorem returned {cfg : Arch.X86.Config} {w u : LinkedBlock.State p}
    (step : (SyscallEntry.returnMachine p space cfg i).step w (.vis (.syscallReturn i)) u) :
    (u.cpus i).arch.mode = .user ∧ ((u.cpus i).arch.read .efer)[0] = true := by
  obtain ⟨_, _, j, c, ⟨op, ⟨rfl, rfl⟩, ok, exec⟩, rfl⟩ := step
  have state := congrArg Prod.snd exec
  change { w.cpus j with arch := Arch.X86.sysret (w.cpus j).arch } = c at state
  subst c
  simp only [replaceCpu, ↓reduceIte]
  exact ⟨rfl, ok.2.1⟩

end Solver.EndToEnd.UserSegment
