import Solver.CallGraph.ABIProjection
import Solver.Certificate.HeapInvariant
import Solver.Certificate.LinkedFrame

/-! Fresh extraction is compared by definitional equality in
test_abi_heap_unbounded.py, including the phis and both successors. -/
namespace UnboundedBench
open Klean.Llvm Solver.Certificate Solver.CallGraph

def fn_isblank : Fn :=
  { name := "isblank", params := [("c", .i 32)], ret := .i 32
    blocks := [⟨"entry", [
      ⟨some "cmp", .icmp .eq 32 (.reg "c") (.int 32 32)⟩,
      ⟨some "cmp1", .icmp .eq 32 (.reg "c") (.int 32 9)⟩,
      ⟨some "0", .binop .or {} 1 (.reg "cmp") (.reg "cmp1")⟩,
      ⟨some "lor.ext", .zext 1 32 (.reg "0")⟩], .ret (some (.reg "lor.ext"))⟩] }

def forwarding (name target arg : String) (params : List (String × Ty)) : Fn :=
  { name, params, ret := .i 32
    blocks := [⟨"entry", [⟨some "call", .call {
      callee := .fn target, args := [.reg arg], ret := some (.i 32) }⟩],
      .ret (some (.reg "call"))⟩] }

def fn_iswblank := forwarding "iswblank" "isblank" "wc" [("wc", .i 32)]
def fn___iswblank_l := forwarding "__iswblank_l" "iswblank" "c" [("c", .i 32), ("l", .ptr)]

def scan : Block :=
  ⟨"3", [
    ⟨some "4", .phi (.i 64) [(.reg "1", "entry"), (.reg "10", "3")]⟩,
    ⟨some "5", .phi .ptr [(.reg "0", "entry"), (.reg "6", "3")]⟩,
    ⟨some "6", .load .ptr (.reg "5") 0⟩,
    ⟨some "7", .icmp .eq .ptr (.reg "6") .null⟩,
    ⟨some "8", .icmp .eq 64 (.reg "4") (.int 64 0)⟩,
    ⟨some "9", .select (.reg "7") (.i 1) (.int 64 1) (.reg "8")⟩,
    ⟨some "10", .binop .add {} 64 (.reg "4") (.int 64 (-1))⟩],
    .cbr (.reg "9") "11" "3"⟩

def fn_seq_hlist_start : Fn :=
  { name := "seq_hlist_start", params := [("0", .ptr), ("1", .i 64)], ret := .ptr
    blocks := [⟨"entry", [], .br "3"⟩, scan, ⟨"11", [], .ret (some (.reg "6"))⟩] }

/- The two wrappers reserve one word each before the nested CALL.
Track both outstanding return addresses and the complete instruction bytes. -/
def outer : LinkedStack.Slots := [(0 - 16, 0x1046)]
def both : LinkedStack.Slots := (0 - 32, 0x1036) :: outer

def code : LinkedStack.Graph := [
  ((0x1000, 0 - 32, both), [0x83, 0xff, 0x20]),
  ((0x1003, 0 - 32, both), [0x0f, 0x94, 0xc0]),
  ((0x1006, 0 - 32, both), [0x83, 0xff, 0x09]),
  ((0x1009, 0 - 32, both), [0x0f, 0x94, 0xc1]),
  ((0x100c, 0 - 32, both), [0x08, 0xc1]),
  ((0x100e, 0 - 32, both), [0x0f, 0xb6, 0xc1]),
  ((0x1011, 0 - 32, both), [0xc3]),
  ((0x1030, 0 - 16, outer), [0x50]),
  ((0x1031, 0 - 24, outer), [0xe8, 0xca, 0xff, 0xff, 0xff]),
  ((0x1036, 0 - 24, outer), [0x59]),
  ((0x1037, 0 - 16, outer), [0xc3]),
  ((0x1040, LinkedStack.initial), [0x50]),
  ((0x1041, 0 - 8, []), [0xe8, 0xea, 0xff, 0xff, 0xff]),
  ((0x1046, 0 - 8, []), [0x59]),
  ((0x1047, LinkedStack.initial), [0xc3])]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem linked_frame : LinkedFrame.Verified 0x1040 0 code 32 :=
  LinkedFrame.verified (fun _ => []) (by decide +kernel) (by decide +kernel)

namespace Machine
open Solver.Core Solver.Machine.Image LinkedStack

/-- Filter by a candidate topological order. The decoder must validate
every edge, including both returns to lower stack depths. -/
def lower (g : LinkedStack.Graph) (rank : Nat → Nat) (pc : Nat) : LinkedStack.Graph :=
  g.filter fun row => decide (rank row.1.1 < rank pc)

def ranked (g : LinkedStack.Graph) (peak : Nat) (rank : Nat → Nat) : Bool :=
  g.all fun ((pc, c), bs) =>
    let nr := BitVec.ofNat 64 pc + BitVec.ofNat 64 bs.length
    bs != [0x0f, 0x05] && (decode bs).any fun i =>
      !i.cut && !i.simd && !i.op.lockIllegal && allowed peak false c nr i &&
      linked (lower g rank pc) c nr i

private theorem terminate {g : LinkedStack.Graph} {peak : Nat} {rank : Nat → Nat}
    (ok : ranked g peak rank = true) {base : X86.Val} (s : State)
    (bound : LinkedFlow.Bound (LinkedStack.code g) s.memory)
    (start : ready g base (cpu s) (context s)) :
    ∃ t, Reachable (machine g) s t ∧ context t = none := by
  generalize num : rank (cpu s).rip.toNat = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases ctx : context s with
    | none => exact ⟨s, .refl _, ctx⟩
    | some c =>
      rw [ctx] at start
      obtain ⟨bs, hit⟩ := Option.isSome_iff_exists.mp start.2.1
      have row : (((cpu s).rip.toNat, c), bs) ∈ g := by
        obtain ⟨xs, ys, rfl, _⟩ := List.lookup_eq_some_iff.mp hit
        simp
      have bytes : fetch s.memory (cpu s).rip.toNat bs.length = bs :=
        bound _ (List.mem_map.mpr ⟨_, row, rfl⟩)
      obtain ⟨cut, decoded⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ row)
      obtain ⟨i, dec, good⟩ := (Option.any_eq_true _ _).mp decoded
      simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ofNat_toNat, BitVec.setWidth_eq] at good
      obtain ⟨⟨⟨⟨ordinary, scalar⟩, legal⟩, permit⟩, edges⟩ := good
      have run : i ≠ .syscall := by rintro rfl; contradiction
      have next := (advanceFrom (cpu s) i bs.length start.1 start.2.2.1 start.2.2.2
        run legal permit edges).2.resolve_right (fun bad => by simp [scalar] at bad)
      let t := retire s (X86.step ⟨i.op, bs.length⟩ (cpu s))
        (update c ((cpu s).rip + BitVec.ofNat 64 bs.length) i)
      have step : (machine g).step s .tau t := by
        refine ⟨rfl, ?_⟩
        simp [issue, ctx, start.1, guard, hit, bytes, bne_iff_ne.mp cut, dec, t]
      change ready (lower g rank (cpu s).rip.toNat) base (cpu t) (context t) at next
      cases done : context t with
      | none => exact ⟨t, ⟨_, .single step⟩, done⟩
      | some d =>
        rw [done] at next
        obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp next.2.1
        have member : (((cpu t).rip.toNat, d), b) ∈ lower g rank (cpu s).rip.toNat := by
          obtain ⟨xs, ys, eq, _⟩ := List.lookup_eq_some_iff.mp found
          rw [eq]
          simp
        obtain ⟨mem, lt⟩ := List.mem_filter.mp member
        have decrease : rank (cpu t).rip.toNat < n := num ▸ of_decide_eq_true lt
        have again : ready g base (cpu t) (context t) := by
          rw [done]
          exact ⟨next.1, List.lookup_isSome_iff.mpr ⟨_, mem, by simp⟩, next.2.2⟩
        obtain ⟨u, ⟨tr, more⟩, endCtx⟩ := ih _ decrease t bound again rfl
        exact ⟨u, ⟨_, .step step more⟩, endCtx⟩

def order (pc : Nat) : Nat :=
  [0x1047, 0x1046, 0x1037, 0x1036, 0x1011, 0x100e, 0x100c, 0x1009,
    0x1006, 0x1003, 0x1000, 0x1031, 0x1030, 0x1041, 0x1040].idxOf pc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem decreases : ranked UnboundedBench.code 32 order = true := by decide +kernel


def physical : AMD64 → X86.GPR
  | .rax => .rax | .rbx => .rbx | .rcx => .rcx | .rdx => .rdx
  | .rsi => .rsi | .rdi => .rdi | .rbp => .rbp | .r8 => .r8
  | .r9 => .r9 | .r10 => .r10 | .r11 => .r11 | .r12 => .r12
  | .r13 => .r13 | .r14 => .r14 | .r15 => .r15

abbrev Protected := { off : X86.Val // below 32 off = false } → BitVec 8

def project {F : Type} (observe : Protected → F) (base sp : X86.Val) (a : X86.Cpu) :
    ABIState AMD64 F where
  regs r := (a.regs.get (physical r)).toNat
  sp := sp.toNat
  pc := a.rip.toNat
  frame := observe (fun x => a.mem.read (base + x.val))

/-- Before the external CALL the caller's RSP was eight bytes above
the entry stack word. The actual RET must restore it and consume that
word. Every observation outside the two nested activations is preserved. -/
private theorem machine_b3 {F : Type} (observe : Protected → F) (s : State)
    (start : context s = some initial) (running : (cpu s).stopped = false)
    (rip : (cpu s).rip.toNat = 0x1040)
    (bytes : LinkedFlow.Bound (LinkedStack.code UnboundedBench.code) s.memory)
    (align : ((cpu s).regs.get .rsp + 8).toNat % 16 = 0)
    (canon : X86.canonical ((cpu s).readMem .q ((cpu s).regs.get .rsp)) = true) :
    let base := (cpu s).regs.get .rsp
    ∃ t, Reachable (machine UnboundedBench.code) s t ∧ context t = none ∧
      (cpu t).stopped = false ∧ CallFrame (sysVAMD64 F) ABIState.frame
        (project observe base (base + 8) (cpu s))
        (project observe base ((cpu t).regs.get .rsp) (cpu t))
        ((cpu s).readMem .q base).toNat := by
  let base := (cpu s).regs.get .rsp
  have sat := linked_frame.1.1 s start running rip bytes
  have ready0 : ready UnboundedBench.code base (cpu s) (context s) := by
    rw [start]
    refine ⟨running, ?_, by simp [initial, base], by simp [initial, intact]⟩
    rw [rip]
    rfl
  obtain ⟨t, path, done⟩ := terminate decreases s bytes ready0
  obtain ⟨_, _, keep, _, ret⟩ := sat.reachPost t path
  have returnedOk := ret done
  rw [returned, ite_eq_left canon] at returnedOk
  obtain ⟨live, pc, sp⟩ := returnedOk
  refine ⟨t, path, done, live, align, ?_, ?_, ?_, ?_, congrArg BitVec.toNat pc⟩
  · rw [sp]
    exact align
  · exact congrArg BitVec.toNat sp
  · intro r saved
    have mem : physical r ∈ LinkedFrame.registers := by
      cases r <;> simp [sysVAMD64, LinkedFrame.registers, physical] at saved ⊢
    exact congrArg BitVec.toNat (linked_frame.2 s t start running rip bytes path done _ mem)
  · exact congrArg observe (funext fun x => keep x.val x.property)

def imageByte (addr : UInt64) : UInt8 :=
  (UnboundedBench.code.findSome? fun ((pc, _), bs) =>
    if pc ≤ addr.toNat then bs[addr.toNat - pc]? else none).getD 0

def initialCPU : X86.Cpu :=
  ((({ rip := 0x1040 } : X86.Cpu).setReg .q .rsp 4088).setReg .q .rdi 9).writeMem .q 4088 77

def initialState : State :=
  ⟨fun _ => ⟨initialCPU, some initial, (), ()⟩, imageByte, (), fun _ => (), (), (), ()⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mapped : LinkedFlow.Bound (LinkedStack.code UnboundedBench.code)
    initialState.memory := by
  unfold LinkedFlow.Bound LinkedStack.code
  decide +kernel

example : ∃ t, Reachable (machine UnboundedBench.code) initialState t ∧ context t = none ∧
    (cpu t).stopped = false ∧ (cpu t).rip.toNat = 77 := by
  obtain ⟨t, path, done, active, frame⟩ :=
    machine_b3 id initialState rfl rfl rfl mapped rfl rfl
  exact ⟨t, path, done, active, frame.linked⟩

end Machine

/-- The arguments are read from the incoming register file. The only
external reply supplied to either wrapper is its verified inner result
and only for the exact name and argument vector. -/
abbrev X (F : Type) := ABIState AMD64 F
variable {F : Type}

def blank (x : Nat) : Nat :=
  if maskU 32 x == 32 || maskU 32 x == 9 then 1 else 0

private theorem leaf_value (x fuel : Nat) :
    runEntry fn_isblank (fuel + 1) [x] = some (blank x) := by
  let a := if maskU 32 x == 32 then 1 else 0
  let b := if maskU 32 x == 9 then 1 else 0
  change some (maskU 32 (maskU 1 ((BitVec.ofNat 1 a ||| BitVec.ofNat 1 b).toNat))) = _
  unfold blank
  dsimp only [a, b]
  cases (maskU 32 x == 32) <;> cases (maskU 32 x == 9) <;> rfl

def result (s : X F) (pc value : Nat) : X F :=
  { s with pc, regs := fun r => if r = .rax then value else s.regs r }

def leaf (fuel pc : Nat) (s : X F) : Option (X F) :=
  (runEntry fn_isblank (fuel + 1) [s.regs .rdi]).map (result s pc)

def enterCall (target : Nat) (s : X F) : X F := { s with pc := target, sp := s.sp - 16 }

private theorem run_middle (x fuel y : Nat) (r : Rt) (ok : r.callRet "isblank" [x] = some y) :
    runEntry fn_iswblank (fuel + 1) [x] r = some y := by
  let st := entryState fn_iswblank [x] r
  have h : applyInstr st (some "call") (.call {
      callee := .fn "isblank", args := [.reg "wc"], ret := some (.i 32) }) =
      some (st.set "call" (.word y)) := by
    change (r.callRet "isblank" [x]).bind (fun w => some (st.set "call" (.word w))) = _
    rw [ok]
    rfl
  unfold runEntry runEntryValue
  rw [runFn]
  simp only [fn_iswblank, forwarding, List.find?, beq_self_eq_true, runBlock, List.foldl, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, st] at *
  rw [h]
  rfl

private theorem run_outer (x l fuel y : Nat) (r : Rt) (ok : r.callRet "iswblank" [x] = some y) :
    runEntry fn___iswblank_l (fuel + 1) [x, l] r = some y := by
  let st := entryState fn___iswblank_l [x, l] r
  have h : applyInstr st (some "call") (.call {
      callee := .fn "iswblank", args := [.reg "c"], ret := some (.i 32) }) =
      some (st.set "call" (.word y)) := by
    change (r.callRet "iswblank" [x]).bind (fun w => some (st.set "call" (.word w))) = _
    rw [ok]
    rfl
  unfold runEntry runEntryValue
  rw [runFn]
  simp only [fn___iswblank_l, forwarding, List.find?, beq_self_eq_true, runBlock, List.foldl, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, st] at *
  rw [h]
  rfl

def resume (f : Fn) (target : String) (fuel pc : Nat) (args : List Nat) (b : X F) :
    Option (X F) :=
  let rt : Rt := { mem := .empty, callRet := fun name xs =>
    if name = target ∧ xs = args.take 1 then some (b.regs .rax) else none }
  (runEntry f (fuel + 1) args rt).map (result { b with sp := b.sp + 16 } pc)

def middle (fuel pc : Nat) (s : X F) :=
  linkedCall (sysVAMD64 F) (enterCall 0x1000) (leaf fuel 0x1036)
    (resume fn_iswblank "isblank" fuel pc [s.regs .rdi]) 0x1036 s

def libc (fuel pc : Nat) (s : X F) :=
  linkedCall (sysVAMD64 F) (enterCall 0x1030) (middle fuel 0x1046)
    (resume fn___iswblank_l "iswblank" fuel pc [s.regs .rdi, s.regs .rsi]) 0x1046 s

private theorem leaf_summary (fuel pc : Nat) (s : X F) (align : s.sp % 16 = 0) :
    Returns (sysVAMD64 F) ABIState.frame (leaf fuel pc) s pc [s.regs .rdi]
      [blank (s.regs .rdi)] := by
  refine typed_call_frame (t := result s pc (blank (s.regs .rdi))) rfl ?_ rfl align align rfl ?_ rfl rfl
  · simp [leaf, leaf_value]
  · intro r hr
    cases r <;> first | rfl | exact absurd (by simp [sysVAMD64]) hr

private theorem leave_summary {s b : X F} {link v : Nat} {ret : X F → Option (X F)}
    (pc target : Nat) (align : s.sp % 16 = 0) (space : 16 ≤ s.sp)
    (ok : CallFrame (sysVAMD64 F) ABIState.frame (enterCall target s) b link)
    (out : (sysVAMD64 F).hasValues b (sysVAMD64 F).resultRegs [v])
    (exec : ret b = some (result { b with sp := b.sp + 16 } pc (b.regs .rax))) :
    ∃ u, ret b = some u ∧ (sysVAMD64 F).aligned u ∧ (sysVAMD64 F).stackPtr u =
      (sysVAMD64 F).stackPtr s ∧ (sysVAMD64 F).PreservesCalleeSaved b u ∧
      u.frame = s.frame ∧ (sysVAMD64 F).returnSite u = pc ∧
      (sysVAMD64 F).hasValues u (sysVAMD64 F).resultRegs [v] := by
  have sp : b.sp = s.sp - 16 := ok.stack
  refine ⟨_, exec, ?_, ?_, ?_, ok.intact, rfl, out⟩
  · change (b.sp + 16) % 16 = 0
    omega
  · change b.sp + 16 = s.sp
    omega
  · intro r _
    cases r <;> rfl

private theorem middle_summary (fuel pc : Nat) (s : X F)
    (align : s.sp % 16 = 0) (space : 16 ≤ s.sp) :
    Returns (sysVAMD64 F) ABIState.frame (middle fuel pc) s pc [s.regs .rdi]
      [blank (s.regs .rdi)] := by
  have callee := leaf_summary fuel 0x1036 (enterCall 0x1000 s)
    (by change (s.sp - 16) % 16 = 0; omega)
  obtain ⟨input, u, exec, frame, out⟩ := nested_call_compose (a := sysVAMD64 F)
    (args := [s.regs .rdi]) (frame := ABIState.frame) (s := s) (enter := enterCall 0x1000)
    (resume := resume fn_iswblank "isblank" fuel pc [s.regs .rdi])
    (results := [blank (s.regs .rdi)]) (site := pc) rfl align (fun _ _ => rfl) callee
    (fun b ok value => leave_summary pc _ align space ok value (by
      dsimp only [resume]
      rw [run_middle (y := b.regs .rax) _ _] <;> simp))
  exact ⟨input, u, exec, frame, out⟩

private theorem b3 (fuel pc : Nat) (s : X F)
    (align : s.sp % 16 = 0) (space : 32 ≤ s.sp) :
    LinkedFrame.Verified 0x1040 0 code 32 ∧
    Returns (sysVAMD64 F) ABIState.frame (libc fuel pc) s pc [s.regs .rdi, s.regs .rsi]
      [blank (s.regs .rdi)] := by
  have callee := middle_summary fuel 0x1046 (enterCall 0x1030 s)
    (by change (s.sp - 16) % 16 = 0; omega) (by change 16 ≤ s.sp - 16; omega)
  obtain ⟨input, u, exec, frame, out⟩ := nested_call_compose (a := sysVAMD64 F)
    (args := [s.regs .rdi, s.regs .rsi]) (frame := ABIState.frame) (s := s)
    (enter := enterCall 0x1030)
    (resume := resume fn___iswblank_l "iswblank" fuel pc [s.regs .rdi, s.regs .rsi])
    (results := [blank (s.regs .rdi)]) (site := pc) rfl align (fun _ _ => rfl) callee
    (fun b ok value => leave_summary pc _ align (by omega) ok value (by
      dsimp only [resume]
      rw [run_outer (y := b.regs .rax) _ _ _] <;> simp))
  exact ⟨linked_frame, input, u, exec, frame, out⟩

def witness : X (List Nat) := ⟨fun _ => 9, 4096, 0x1040, [17, 42]⟩

example : Returns (sysVAMD64 _) ABIState.frame (libc 0 77) witness 77 [9, 9] [1] :=
  (b3 0 77 witness rfl (by decide)).2

/-- An arbitrary finite stack of forwarding callers above the actual
three musl bodies. Each pair supplies the target and its continuation. -/
def callers (fuel : Nat) : List (Nat × Nat) → Nat → X F → Option (X F)
  | [], pc => libc fuel pc
  | (target, link) :: rest, pc =>
      linkedCall (sysVAMD64 F) (enterCall target) (callers fuel rest link)
        (fun b => some (result { b with sp := b.sp + 16 } pc (b.regs .rax))) link

private theorem b3_nested (fuel : Nat) (links : List (Nat × Nat)) (pc : Nat) (s : X F)
    (align : s.sp % 16 = 0) (space : 32 + 16 * links.length ≤ s.sp) :
    Returns (sysVAMD64 F) ABIState.frame (callers fuel links pc) s pc
      [s.regs .rdi, s.regs .rsi] [blank (s.regs .rdi)] := by
  induction links generalizing s pc with
  | nil => exact (b3 fuel pc s align (by simpa using space)).2
  | cons pair rest ih =>
    obtain ⟨target, link⟩ := pair
    rw [List.length_cons] at space
    have child := ih link (enterCall target s) (by change (s.sp - 16) % 16 = 0; omega)
      (by change 32 + 16 * rest.length ≤ s.sp - 16; omega)
    rw [callers]
    exact nested_call_compose rfl align (fun _ _ => rfl) child
      (fun _ ok value => leave_summary (ret := fun b =>
        some (result { b with sp := b.sp + 16 } pc (b.regs .rax)))
        pc target align (by omega) ok value rfl)

/-- The same composition rule with a link register instead of a
stack return slot. The inner callee forwards its first argument. -/
private theorem arm_nested (s : ABIState (Fin 31) F) (link : Nat)
    (align : s.sp % 16 = 0) :
    let enter := fun a : ABIState (Fin 31) F =>
      { a with regs := fun r => if r = 30 then link else a.regs r }
    let ret := fun a : ABIState (Fin 31) F => some { a with pc := a.regs 30 }
    let resumeOuter := fun b : ABIState (Fin 31) F => some { b with pc := s.regs 30 }
    Returns (aarch64 F) ABIState.frame (linkedCall (aarch64 F) enter ret resumeOuter link)
      s (s.regs 30) [s.regs 0] [s.regs 0] := by
  intro enter ret resumeOuter
  have child : Returns (aarch64 F) ABIState.frame ret (enter s) link [s.regs 0] [s.regs 0] :=
    typed_call_frame (t := ({ enter s with pc := link } : ABIState (Fin 31) F)) rfl rfl rfl align align rfl
      (fun _ _ => rfl) rfl rfl
  refine nested_call_compose rfl align ?_ child ?_
  · intro r hr
    have ne : r ≠ 30 := by rintro rfl; exact absurd hr (by simp [aarch64])
    change (if r = 30 then link else s.regs r) = _
    exact ite_eq_right ne
  · intro b ok value
    exact ⟨{ b with pc := s.regs 30 }, rfl, ok.exit, ok.stack, fun _ _ => rfl,
      ok.intact, rfl, value⟩

/- seq_hlist_start reads an aligned first field, including the head
sentinel. Its last load is either null or the selected list element. -/
abbrev node : TypeId := 1

def LinkedHeap (h : Heap) (m : Mem) : Prop :=
  ∀ p q r, h.load node p = some (q, r) → p % 8 = 0 ∧
    ∃ raw, m.loadLE (blockOf p) (ofsOf p) 8 = some raw ∧
      m.hasPoison (blockOf p) (ofsOf p) 8 = false ∧ maskU 64 raw = q

def Incoming (s : Rt) (p i : Nat) : Prop :=
  s.phiRegs = none ∧
  ((s.pred = "entry" ∧ s.get "0" = some (.word p) ∧ s.get "1" = some (.word i)) ∨
   (s.pred = "3" ∧ s.get "6" = some (.word p) ∧ s.get "10" = some (.word i)))

def phi1 (s : Rt) (i : Nat) : Rt := { s.set "4" (.word i) with phiRegs := some s.regs }
def phi2 (s : Rt) (p i : Nat) : Rt := (phi1 s i).set "5" (.word p)

private theorem phis {s : Rt} {p i : Nat} (inc : Incoming s p i) :
    applyInstr s (some "4") (.phi (.i 64) [(.reg "1", "entry"), (.reg "10", "3")]) =
      some (phi1 s i) ∧
    applyInstr (phi1 s i) (some "5") (.phi .ptr [(.reg "0", "entry"), (.reg "6", "3")]) =
      some (phi2 s p i) := by
  have same : s.phiSource = s := by
    have eq := inc.1
    cases s
    simp_all [Rt.phiSource]
  have saved : (phi1 s i).phiSource = s := by
    have eq := inc.1
    cases s
    simp_all [Rt.phiSource, phi1, Rt.set]
  have pred : (phi1 s i).pred = s.pred := rfl
  rcases inc.2 with ⟨h, hp, hi⟩ | ⟨h, hp, hi⟩ <;>
    simp [applyInstr, pred, h, same, saved, evalScalar, hp, hi] <;> exact ⟨rfl, rfl⟩

def decIndex (i : Nat) := maskU 64 ((BitVec.ofNat 64 i).toNat + 18446744073709551615)

def afterLoad (s : Rt) (p i q : Nat) : Rt :=
  let isNull := if q == 0 then 1 else 0
  let last := if maskU 64 i == 0 then 1 else 0
  let stop := if maskU 1 isNull != 0 then 1 else last
  let a := (phi2 s p i).set "6" (.word q)
  let b := (a.set "7" (.word isNull)).set "8" (.word last)
  (b.set "9" (.word stop)).set "10" (.word (decIndex i))

private theorem run_scan {s : Rt} {h : Heap} {p i q r : Nat}
    (inc : Incoming s p i) (mem : LinkedHeap h s.mem) (load : h.load node p = some (q, r)) :
    runBlock s scan = some (afterLoad s p i q, scan.term) := by
  obtain ⟨_, raw, read, clean, val⟩ := mem _ _ _ load
  have get : applyInstr (phi2 s p i) (some "6") (.load .ptr (.reg "5") 0) =
      some ((phi2 s p i).set "6" (.word q)) := by
    change (s.mem.loadLE (blockOf p) (ofsOf p) 8).bind (fun x =>
      some ((phi2 s p i).set "6" (if s.mem.hasPoison (blockOf p) (ofsOf p) 8
        then .poison else .word (maskU 64 x)))) = _
    rw [read]
    simp only [Option.bind_some, clean, Bool.false_eq_true, ite_false, val]
  simp only [scan, runBlock, List.foldl, (phis inc).1, (phis inc).2, get]
  rfl

private theorem branch (s : Rt) (p i q : Nat) :
    finish (afterLoad s p i q) .ptr scan.term =
      some (.jump (if q == 0 || maskU 64 i == 0 then "11" else "3")) := by
  let isNull := if q == 0 then 1 else 0
  let last := if maskU 64 i == 0 then 1 else 0
  change some (Exit.jump (if maskU 1 (if maskU 1 isNull != 0 then 1 else last) != 0
    then "11" else "3")) = _
  dsimp only [isNull, last]
  by_cases a : q = 0 <;> by_cases b : maskU 64 i = 0 <;> simp [a, b] <;> decide

private theorem scan_step {s : Rt} {h : Heap} {p i q r : Nat} (fuel : Nat)
    (inc : Incoming s p i) (mem : LinkedHeap h s.mem) (load : h.load node p = some (q, r)) :
    runFn fn_seq_hlist_start (fuel + 1) s "3" =
      runFn fn_seq_hlist_start fuel ((afterLoad s p i q).arrive "3")
        (if q == 0 || maskU 64 i == 0 then "11" else "3") := by
  have found : fn_seq_hlist_start.blocks.find? (fun b => b.label == "3") = some scan := rfl
  rw [runFn, found]
  simp only [Option.bind_eq_bind, Option.bind_some, run_scan inc mem load,
    show fn_seq_hlist_start.ret = Ty.ptr from rfl, branch]
  rfl

private theorem loop_total {h : Heap} {p n : Nat} (rep : ListRep node h p n) (nz : p ≠ 0)
    (i : Nat) (s : Rt) (inc : Incoming s p i) (mem : LinkedHeap h s.mem) :
    ∃ v, runFn fn_seq_hlist_start (n + 1) s "3" = some (.word v) ∧
      ListRep node h v (n - 1 - maskU 64 i) := by
  induction rep generalizing s i with
  | nil => contradiction
  | @cons p q r n _ load _ tail ih =>
    rw [scan_step _ inc mem load]
    by_cases null : q = 0
    · subst q
      cases tail with
      | nil => exact ⟨0, rfl, by simp; exact .nil⟩
      | cons bad => contradiction
    by_cases first : maskU 64 i = 0
    · simp only [first, beq_self_eq_true, Bool.or_true, ite_true, Nat.add_sub_cancel,
        Nat.sub_zero]
      exact ⟨q, rfl, tail⟩
    have pos : 0 < maskU 64 i := Nat.pos_of_ne_zero first
    have dec : maskU 64 (decIndex i) = maskU 64 i - 1 := by
      simp only [decIndex, maskU, BitVec.toNat_ofNat, Nat.mod_mod] at pos ⊢
      have bound := Nat.mod_lt i (by decide : 0 < 2 ^ 64)
      have shift (x : Nat) (hx : 0 < x) : x + 18446744073709551615 = x - 1 + 2 ^ 64 := by omega
      rw [shift _ pos,
        Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound)]
    have incoming : Incoming ((afterLoad s p i q).arrive "3") q (decIndex i) :=
      ⟨rfl, .inr ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨v, done, rest⟩ := ih null _ _ incoming mem
    simp [null, first]
    rw [dec, show n - 1 - (maskU 64 i - 1) = n - maskU 64 i by rw [Nat.sub_sub, Nat.add_sub_of_le pos]] at rest
    exact ⟨v, done, rest⟩

/-- n data nodes plus a non-null head sentinel. The block count follows
the list length. Any index, including an out-of-range index, is safe. -/
private theorem traverse {h : Heap} {p n : Nat} (rep : ListRep node h p (n + 1))
    (i : Nat) (m : Mem) (mem : LinkedHeap h m) :
    ∃ v, runEntry fn_seq_hlist_start (n + 3) [p, i] { mem := m } = some v ∧
      ListRep node h v (n - maskU 64 i) := by
  have nz : p ≠ 0 := by cases rep with | cons nz => exact nz
  let s := (entryState fn_seq_hlist_start [p, i] { mem := m }).arrive "entry"
  obtain ⟨v, run, rest⟩ := loop_total rep nz i s ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩ mem
  refine ⟨v, ?_, rest⟩
  change (runFn fn_seq_hlist_start (n + 2) s "3").bind Scalar.concrete = _
  rw [run]
  rfl

/- One local footprint per published node. Every non-null successor is
itself a root, so all reachable fields are covered. -/
def chains : TypeInvariant node where
  Ghost := Nat × Nat
  valid h p g := g.1 = p ∧ ListRep node h p g.2
  footprint g := [g.1]
  rank := Prod.snd

private theorem invariant_iff {h : Heap} : chains.Holds h ↔
    ∀ p, h.Published node p → ListRep node h p (h.depth p) := by
  constructor
  · intro ok p pub
    obtain ⟨g, ⟨_, rep⟩, eq, _⟩ := ok p pub
    exact (show g.2 = h.depth p from eq) ▸ rep
  · intro all p pub
    have rep := all p pub
    refine ⟨(p, h.depth p), ⟨rfl, rep⟩, rfl, List.mem_cons_self .., ?_⟩
    intro q mem
    have eq : q = p := List.mem_singleton.mp mem
    subst q
    have nz := pub.1
    generalize h.depth p = n at rep
    cases rep with
    | nil => contradiction
    | cons _ load => simp [load]

/-- Replace an unreferenced root. Both publication and replacement of
a live head write its actual next pointer and recompute its rank. -/
def install (h : Heap) (p q : Nat) : Heap where
  kind x := if x = p then node else h.kind x
  phase x := if x = p then .published else h.phase x
  fields x := if x = p then some (q, 0) else h.fields x
  depth x := if x = p then (if q = 0 then 0 else h.depth q) + 1 else h.depth x

inductive link (fromPhase : ObjectPhase) : Writer where
  | write {h : Heap} {p q : Nat} : p ≠ 0 → h.phase p = fromPhase →
      (∀ x r, h.load node x ≠ some (p, r)) →
      q ≠ p → (q = 0 ∨ h.Published node q) → link fromPhase h (install h p q)

private theorem keep_chain {h : Heap} {p q x n : Nat}
    (fresh : ∀ y r, h.load node y ≠ some (p, r))
    (rep : ListRep node h x n) (ne : x ≠ p) :
    ListRep node (install h p q) x n := by
  induction rep with
  | nil => exact .nil
  | @cons _ _ r _ nz load depth _ ih =>
    refine .cons (r := r) nz ?_ ?_ (ih (by rintro rfl; exact fresh _ _ load))
    · simpa [Heap.load, install, ne] using load
    · simpa [install, ne] using depth

private theorem preserves (phase : ObjectPhase) : PreservesInv chains (link phase) := by
  intro h k ok step
  have all := invariant_iff.mp ok
  apply invariant_iff.mpr
  cases step with
  | @write _ p q nz _ fresh ne good =>
    intro x pub
    by_cases eq : x = p
    · subst x
      have rest : ListRep node (install h p q) q (if q = 0 then 0 else h.depth q) := by
        rcases good with rfl | live
        · exact .nil
        · rw [ite_eq_right live.1]
          exact keep_chain fresh (all q live) ne
      simp only [install, ite_true]
      exact .cons (r := 0) nz (by simp [Heap.load, nz]) (by simp) rest
    · have old : h.Published node x := by simpa [Heap.Published, install, eq] using pub
      rw [show (install h p q).depth x = h.depth x by simp [install, eq]]
      exact keep_chain fresh (all x old) eq

def image : List Writer := [link .constructing, link .published]
private theorem checked : CheckedImage chains image :=
  .cons (preserves .constructing) (.cons (preserves .published) .nil)

def emptyHeap : Heap := ⟨fun _ => node, fun _ => .constructing, fun _ => none, fun _ => 0⟩

/-- No list-shape or preservation hypothesis. These follow from the
initial state and the complete sequence of image transitions. -/
private theorem b5 {h : Heap} (path : HeapReachable image emptyHeap h)
    (p n i : Nat) (pub : h.Published node p) (depth : h.depth p = n + 1)
    (m : Mem) (mem : LinkedHeap h m) :
    Executes (listStep node h) p (n + 1) 0 ∧
    ∃ v, runEntry fn_seq_hlist_start (n + 3) [p, i] { mem := m } = some v ∧
      ListRep node h v (n - maskU 64 i) := by
  have init : chains.Holds emptyHeap := by
    intro x hp
    cases hp.2.2
  have rep := invariant_iff.mp (heap_invariant_reachable checked init path) p pub
  rw [depth] at rep
  exact ⟨list_walk_total rep, traverse rep i m mem⟩

/-- The abstract writer image can construct every finite length. The
concrete LLVM statement additionally requires a byte-backed embedding. -/
private theorem all_lengths (n : Nat) :
    ∃ h, HeapReachable image emptyHeap h ∧ h.depth (8 * n) = n ∧
      (8 * n = 0 ∨ h.Published node (8 * n)) ∧
      (∀ p, 8 * n < p → h.phase p = .constructing) ∧
      ∀ x q r, h.load node x = some (q, r) → q ≤ 8 * n := by
  induction n with
  | zero =>
    exact ⟨emptyHeap, .init, rfl, .inl rfl, fun _ _ => rfl, by simp [emptyHeap, Heap.load]⟩
  | succ n ih =>
    obtain ⟨h, path, depth, tail, free, bounded⟩ := ih
    let p := 8 * (n + 1)
    have nz : p ≠ 0 := by unfold p; omega
    have add : link .constructing h (install h p (8 * n)) :=
      .write nz (free _ (by unfold p; omega))
        (fun x r edge => by have := bounded x _ r edge; unfold p at this; omega)
        (by unfold p; omega) tail
    refine ⟨_, .step path ⟨_, .head _, add⟩, ?_, .inr ⟨nz, ?_, ?_⟩, ?_, ?_⟩
    · simp [install, p, depth]
      omega
    · simp [install, p]
    · simp [install, p]
    · intro x lt
      simpa [install, p, Nat.ne_of_gt lt] using free x (by omega)
    · intro x q r edge
      by_cases eq : x = p
      · subst x
        simp [Heap.load, install, nz] at edge
        omega
      · have old : h.load node x = some (q, r) := by simpa [Heap.load, install, eq] using edge
        have := bounded _ _ _ old
        omega

def firstHead := install emptyHeap 8 0
def withTail := install firstHead 16 0
def live := install withTail 8 16

private theorem reachable : HeapReachable image emptyHeap live := by
  have a : link .constructing emptyHeap firstHead :=
    .write (by decide) rfl (by simp [emptyHeap, Heap.load]) (by decide) (.inl rfl)
  have b : link .constructing firstHead withTail := by
    refine .write (by decide) rfl ?_ (by decide) (.inl rfl)
    intro x r
    by_cases e : x = 8 <;> simp [firstHead, install, emptyHeap, Heap.load, e]
  have c : link .published withTail live := by
    refine .write (by decide) rfl ?_ (by decide) (.inr ⟨by decide, rfl, rfl⟩)
    intro x r
    by_cases e : x = 8 <;> by_cases f : x = 16 <;>
      simp [withTail, firstHead, install, emptyHeap, Heap.load, e, f]
  exact .step (.step (.step .init ⟨_, .head _, a⟩) ⟨_, .head _, b⟩)
    ⟨_, .tail _ (.head _), c⟩

def bytes : Mem :=
  ⟨1, [(0, ⟨List.replicate 8 0 ++ [16] ++ List.replicate 15 0,
    List.replicate 24 true, List.replicate 24 false⟩)]⟩

private theorem backed : LinkedHeap live bytes := by
  intro p q r load
  by_cases a : p = 8
  · subst p
    change some (16, 0) = some (q, r) at load
    cases load
    exact ⟨rfl, 16, rfl, rfl, rfl⟩
  by_cases b : p = 16
  · subst p
    change some (0, 0) = some (q, r) at load
    cases load
    exact ⟨rfl, 0, rfl, rfl, rfl⟩
  simp [live, withTail, firstHead, install, emptyHeap, Heap.load, a, b] at load

example (i : Nat) : ∃ v, runEntry fn_seq_hlist_start 4 [8, i] { mem := bytes } = some v ∧
    ListRep node live v (1 - maskU 64 i) :=
  (b5 reachable 8 1 i ⟨by decide, rfl, rfl⟩ rfl bytes backed).2

end UnboundedBench
