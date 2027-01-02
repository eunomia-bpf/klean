import Solver.Llvm.LoopRefinement

/-! Loop elimination for an input-dependent trip count. The old function counts
up to its argument, the new one returns the argument. The new side stays at its
entry while the old side runs, and no termination measure is supplied. -/
open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Loop

private def header : Block :=
  ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
      ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩],
    .cbr (.reg "c") "body" "done"⟩

private def count : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks :=
    [⟨"entry", [], .br "head"⟩, header,
     ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
     ⟨"done", [], .ret (some (.reg "i"))⟩] }

private def direct : Fn :=
  { name := "direct", params := [("n", .i 32)], ret := .i 32,
    blocks := [⟨"entry", [], .ret (some (.arg 0))⟩] }

/-- The value that the header phi selects on this visit. -/
private def incoming (r : Rt) : Nat :=
  if r.pred = "entry" then 0 else ((r.get "next").bind Scalar.concrete).getD 0

private def AtHeader (n : Nat) (r : Rt) : Prop :=
  r.args = [n] ∧ r.phiRegs = none ∧ incoming r ≤ n ∧
    (r.pred = "entry" ∨ r.pred = "body" ∧ r.get "next" = some (.word (incoming r)))

/-- One iteration either leaves with the bound or returns to the header. -/
private theorem from_header {n : Nat} (bound : n < 2 ^ 32) {r : Rt} (h : AtHeader n r) :
    (∃ frame, Returns count "head" r (fun frame' v => frame' = frame ∧ v = .word n)) ∨
      ∃ t, Reaches count "head" r "head" t ∧ AtHeader n t := by
  obtain ⟨args, fresh, le, source⟩ := h
  let k := incoming r
  have small : k < 2 ^ 32 := Nat.lt_of_le_of_lt le bound
  have phi : ∃ s, applyInstr r (some "i")
      (.phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]) =
        some { r.set "i" (.word k) with phiRegs := some s } := by
    rcases source with pred | ⟨pred, next⟩
    · exact ⟨r.regs, by
        simp [applyInstr, pred, Rt.phiSource, fresh, evalScalar, mask, Ty.bits,
          Rt.bindResult, k, incoming, Rt.set]⟩
    · exact ⟨r.regs, by
        have next' : r.get "next" = some (.word k) := next
        simp only [Rt.get] at next'
        simp [applyInstr, pred, Rt.phiSource, fresh, evalScalar, Rt.get, next',
          Rt.bindResult, Rt.set]⟩
  obtain ⟨s, phi⟩ := phi
  let a : Rt := { r.set "i" (.word k) with phiRegs := some s }
  let b : Rt := a.set "c" (.word (if k < n then 1 else 0))
  have cmp : applyInstr a (some "c") (.icmp .ult 32 (.reg "i") (.arg 0)) = some b := by
    have i : a.get "i" = some (.word k) := get_set_self r "i" _
    have arg : a.args = [n] := args
    simp [applyInstr, evalScalar, i, arg, maskU, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt bound, Rt.bindResult, b]
  have body : runInternal r header.body = some b := by
    simp [header, runInternal, internal, phi, a, cmp, guard]
  have bi : b.get "i" = some (.word k) := by
    rw [get_set_ne _ _ (by decide)]
    exact get_set_self r "i" _
  have bc : b.get "c" = some (.word (if k < n then 1 else 0)) := get_set_self a "c" _
  have found : count.blocks.find? (fun x => x.label == "head") = some header := rfl
  by_cases more : k < n
  · right
    let u := b.arrive "head"
    have first : visit count "head" r = some (.goto "body" u) := by
      rw [visit_body found rfl body]
      simp [header, finish, controlWord, maskU, evalVal, evalScalar, bc, more, Scalar.concrete, u]
    let w := u.set "next" (.word (k + 1))
    let t := w.arrive "body"
    have step : k + 1 < 2 ^ 32 := by omega
    have second : visit count "body" u = some (.goto "head" t) := by
      have ui : u.get "i" = some (.word k) := bi
      have add : applyInstr u (some "next") (.binop .add {} 32 (.reg "i") (.int 32 1)) = some w := by
        simp [applyInstr, evalScalar, ui, mask, evalBinary, deferred, evalBinop,
          maskU, Nat.mod_eq_of_lt step, Rt.bindResult, w]
      simp [visit, count, header, localTerm, guard, runInternal, internal, add, finish, t]
    have next : t.get "next" = some (.word (k + 1)) := get_set_self u "next" _
    have value : incoming t = k + 1 := by
      have pred : t.pred = "body" := rfl
      simp [incoming, pred, next, Scalar.concrete]
    exact ⟨t, .step first (.edge second),
      args, rfl, by omega, .inr ⟨rfl, by rw [value]; exact next⟩⟩
  · left
    let u := b.arrive "head"
    have first : visit count "head" r = some (.goto "done" u) := by
      rw [visit_body found rfl body]
      simp [header, finish, controlWord, maskU, evalVal, evalScalar, bc, more, Scalar.concrete, u]
    have ui : u.get "i" = some (.word k) := bi
    have eq : k = n := by omega
    refine ⟨⟨count, ⟨"done", [], .ret (some (.reg "i"))⟩, u⟩,
      .goto first (.exit (frame := ⟨count, ⟨"done", [], .ret (some (.reg "i"))⟩, u⟩)
        (v := .word n) ?_ ⟨rfl, rfl⟩)⟩
    simp [visit, count, header, localTerm, guard, runInternal, finish, evalScalar, ui, eq, Ty.bits]

private theorem direct_returns (n : Nat) (r : Rt) :
    Returns direct "entry" (entryState direct [n] r) (fun _ w => Covers (.word n) w) := by
  refine .exit (frame := ⟨direct, ⟨"entry", [], .ret (some (.arg 0))⟩,
    entryState direct [n] r⟩) (v := .word n) ?_ (.refl _)
  have arg : (entryState direct [n] r).args[0]? = some n := rfl
  have body : runInternal (entryState direct [n] r) [] = some (entryState direct [n] r) := rfl
  rw [visit_body (f := direct) rfl rfl body]
  simp [finish, evalScalar, arg]

/-- The eliminated loop covers the original for every 32-bit bound. -/
private theorem eliminated {n : Nat} (bound : n < 2 ^ 32) (r : Rt) {fuel : Nat}
    {frame : Frame} {v : Scalar}
    (run : runLocalFrame count fuel (entryState count [n] r) "entry" = some (frame, v)) :
    Returns direct "entry" (entryState direct [n] r) (fun _ w => Covers v w) := by
  let start := entryState count [n] r
  let head := start.arrive "entry"
  have enter : visit count "entry" start = some (.goto "head" head) := by
    simp [visit, count, localTerm, guard, runInternal, finish, head]
  have first : AtHeader n head :=
    ⟨rfl, rfl, by change 0 ≤ n; omega, .inl rfl⟩
  refine Returns.simulation (f := count) (post := fun _ v _ w => Covers v w)
    (fun a x b y => b = "entry" ∧ y = entryState direct [n] r ∧
      (a = "entry" ∧ x = start ∨ a = "head" ∧ AtHeader n x))
    ?_ ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩ run
  rintro a x b y ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, at_head⟩⟩ -
  · exact .inr ⟨_, _, _, _, .edge enter, .inl ⟨rfl, rfl⟩, rfl, rfl, .inr ⟨rfl, first⟩⟩
  · rcases from_header bound at_head with ⟨exit, done⟩ | ⟨t, path, next⟩
    · exact .inl ⟨exit, .word n, done, direct_returns n r⟩
    · exact .inr ⟨_, _, _, _, path, .inl ⟨rfl, rfl⟩, rfl, rfl, .inr ⟨rfl, next⟩⟩
