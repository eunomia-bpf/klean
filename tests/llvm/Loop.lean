import Solver.Llvm.Loop

/-! A counting loop whose trip count is an input. No fixed block budget covers
every argument, so the result follows from an invariant at the loop header. -/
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

/-- The value that the header phi selects on this visit. -/
private def incoming (r : Rt) : Nat :=
  if r.pred = "entry" then 0 else ((r.get "next").bind Scalar.concrete).getD 0

private def AtHeader (n : Nat) (label : String) (r : Rt) : Prop :=
  label = "head" ∧ r.args = [n] ∧ r.phiRegs = none ∧ incoming r ≤ n ∧
    (r.pred = "entry" ∨ r.pred = "body" ∧ r.get "next" = some (.word (incoming r)))

private theorem from_header {n : Nat} (bound : n < 2 ^ 32) {r : Rt}
    (h : AtHeader n "head" r) :
    Returns count "head" r (fun _ v => v = .word n) ∨
      ∃ dest t, Reaches count "head" r dest t ∧ AtHeader n dest t ∧
        n - incoming t < n - incoming r := by
  obtain ⟨-, args, fresh, le, source⟩ := h
  let k := incoming r
  have small : k < 2 ^ 32 := Nat.lt_of_le_of_lt le bound
  -- Both predecessors feed the same value to the phi.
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
    refine ⟨"head", t, .step first (.edge second),
      ⟨rfl, args, rfl, by omega, .inr ⟨rfl, by rw [value]; exact next⟩⟩, ?_⟩
    change n - incoming t < n - k
    omega
  · left
    let u := b.arrive "head"
    have first : visit count "head" r = some (.goto "done" u) := by
      rw [visit_body found rfl body]
      simp [header, finish, controlWord, maskU, evalVal, evalScalar, bc, more, Scalar.concrete, u]
    have ui : u.get "i" = some (.word k) := bi
    have eq : k = n := by omega
    refine .goto first (.exit (frame := ⟨count, ⟨"done", [], .ret (some (.reg "i"))⟩, u⟩)
      (v := .word n) ?_ rfl)
    simp [visit, count, header, localTerm, guard, runInternal, finish, evalScalar, ui, eq, Ty.bits]

/-- The loop returns its argument for every 32-bit bound. -/
private theorem count_returns (n : Nat) (bound : n < 2 ^ 32) (r : Rt) :
    Returns count "entry" (entryState count [n] r) (fun _ v => v = .word n) := by
  let t := (entryState count [n] r).arrive "entry"
  have enter : visit count "entry" (entryState count [n] r) = some (.goto "head" t) := by
    simp [visit, count, localTerm, guard, runInternal, finish, t]
  have start : incoming t = 0 := rfl
  exact .goto enter <| .loop (rel := (· < ·)) Nat.lt_wfRel.wf (fun _ s => n - incoming s)
    (AtHeader n) (fun label s h => by
      have head : label = "head" := h.1
      subst label
      exact from_header bound h)
    ⟨rfl, rfl, rfl, by omega, .inl rfl⟩
