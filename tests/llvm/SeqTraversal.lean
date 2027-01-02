import Solver.AxiomGate
import Solver.Certificate.HeapInvariant
import Solver.Llvm.Loop
import Solver.Llvm.Private

/-! Unbounded traversal proofs for `seq_list_start` and `seq_hlist_next` of
Linux `fs/seq_file.c`. tests/summary/test_seq_traversal.py checks the two
declarations below against a fresh extraction. List lengths, indices, node
addresses and memory contents are all universally quantified. -/
namespace SeqTraversal
open Klean.Llvm Klean.Llvm.Loop Solver.Certificate

def fn_seq_list_start : Fn :=
  { name := "seq_list_start", params := [("0", .ptr), ("1", .i 64)], ret := .ptr
    blocks := [
      ⟨"entry", [
        ⟨some "3", .load .ptr (.reg "0") 0⟩,
        ⟨some "4", .icmp .eq .ptr (.reg "3") (.reg "0")⟩], .cbr (.reg "4") "13" "9"⟩,
      ⟨"5", [
        ⟨some "6", .binop .add {} 64 (.reg "11") (.int 64 (-1))⟩,
        ⟨some "7", .load .ptr (.reg "10") 0⟩,
        ⟨some "8", .icmp .eq .ptr (.reg "7") (.reg "0")⟩], .cbr (.reg "8") "13" "9"⟩,
      ⟨"9", [
        ⟨some "10", .phi .ptr [(.reg "7", "5"), (.reg "3", "entry")]⟩,
        ⟨some "11", .phi (.i 64) [(.reg "6", "5"), (.reg "1", "entry")]⟩,
        ⟨some "12", .icmp .eq 64 (.reg "11") (.int 64 0)⟩], .cbr (.reg "12") "13" "5"⟩,
      ⟨"13", [
        ⟨some "14", .phi .ptr [(.null, "entry"), (.null, "5"), (.reg "10", "9")]⟩],
        .ret (some (.reg "14"))⟩] }

def next : Block :=
  ⟨"entry", [
    ⟨some "4", .load (.i 64) (.reg "2") 0⟩,
    ⟨some "5", .binop .add {} 64 (.reg "4") (.int 64 1)⟩,
    ⟨none, .store (.i 64) (.reg "2") (.reg "5") 0⟩,
    ⟨some "6", .icmp .eq .ptr (.reg "0") (.int 64 1)⟩,
    ⟨some "7", .select (.reg "6") .ptr (.reg "1") (.reg "0")⟩,
    ⟨some "8", .load .ptr (.reg "7") 0⟩], .ret (some (.reg "8"))⟩

def fn_seq_hlist_next : Fn :=
  { name := "seq_hlist_next", params := [("0", .ptr), ("1", .ptr), ("2", .ptr)], ret := .ptr
    blocks := [next] }

abbrev node : TypeId := 1

/-- The first pointer of every published node is what memory holds there. -/
def LinkedHeap (h : Heap) (m : Mem) : Prop :=
  ∀ p q r, h.load node p = some (q, r) →
    ∃ raw, m.loadLE (blockOf p) (ofsOf p) 8 = some raw ∧
      m.hasPoison (blockOf p) (ofsOf p) 8 = false ∧ maskU 64 raw = q

private theorem read {r : Rt} {h : Heap} {p q x : Nat} {src dst : String}
    (mem : LinkedHeap h r.mem) (load : h.load node p = some (q, x))
    (get : r.get src = some (.word p)) :
    applyInstr r (some dst) (.load .ptr (.reg src) 0) = some (r.set dst (.word q)) := by
  obtain ⟨raw, load, clean, val⟩ := mem _ _ _ load
  change (evalVal r 64 (.reg src)).bind (fun a =>
    (r.mem.loadLE (blockOf a) (ofsOf a) 8).bind fun v =>
      some (r.set dst (if r.mem.hasPoison (blockOf a) (ofsOf a) 8
        then .poison else .word (maskU 64 v)))) = _
  simp only [evalVal, evalScalar, get, Option.bind_some, Scalar.concrete, load, clean,
    Bool.false_eq_true, ite_false, val]

/- Stated over an arbitrary state, so that replay does not unfold lookups. -/
private theorem get_arrive (t : Rt) (l key : String) : (t.arrive l).get key = t.get key := rfl

/-! ### `seq_list_start` -/

def decIndex (i : Nat) := maskU 64 ((BitVec.ofNat 64 i).toNat + 18446744073709551615)

private theorem decIndex_eq {i : Nat} (pos : 0 < maskU 64 i) :
    maskU 64 (decIndex i) = maskU 64 i - 1 := by
  simp only [decIndex, maskU, BitVec.toNat_ofNat, Nat.mod_mod] at pos ⊢
  have bound := Nat.mod_lt i (by decide : 0 < 2 ^ 64)
  have shift (x : Nat) (hx : 0 < x) : x + 18446744073709551615 = x - 1 + 2 ^ 64 := by omega
  rw [shift _ pos, Nat.add_mod_right,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound)]

/-- The state on an edge into the loop header `9`. -/
def Incoming (s : Rt) (head p i : Nat) : Prop :=
  s.phiRegs = none ∧ s.get "0" = some (.word head) ∧
  ((s.pred = "entry" ∧ s.get "3" = some (.word p) ∧ s.get "1" = some (.word i)) ∨
   (s.pred = "5" ∧ s.get "7" = some (.word p) ∧ s.get "6" = some (.word i)))

def phi10 (s : Rt) (p : Nat) : Rt := { s.set "10" (.word p) with phiRegs := some s.regs }

def header (s : Rt) (p i : Nat) : Rt :=
  ((phi10 s p).set "11" (.word i)).set "12" (.word (if maskU 64 i == 0 then 1 else 0))

def body (s : Rt) (head p i q : Nat) : Rt :=
  ((((header s p i).arrive "9").set "6" (.word (decIndex i))).set "7" (.word q)).set "8"
    (.word (if q == head then 1 else 0))

private theorem get_header {s : Rt} {p i : Nat} {key : String} (a : key ≠ "10") (b : key ≠ "11")
    (c : key ≠ "12") : (header s p i).get key = s.get key := by
  have phi : (phi10 s p).get key = (s.set "10" (.word p)).get key := rfl
  unfold header
  rw [get_set_ne _ _ c, get_set_ne _ _ b, phi, get_set_ne _ _ a]

private theorem run_header {s : Rt} {head p i : Nat} (inc : Incoming s head p i) (blk : Block)
    (found : fn_seq_list_start.blocks.find? (fun b => b.label == "9") = some blk) :
    runBlock s blk = some (header s p i, .cbr (.reg "12") "13" "5") := by
  cases found
  obtain ⟨clean, -, edge⟩ := inc
  have same : s.phiSource = s := by
    cases s
    simp_all [Rt.phiSource]
  have saved : (phi10 s p).phiSource = s := by
    cases s
    simp_all [Rt.phiSource, phi10, Rt.set]
  have first : applyInstr s (some "10") (.phi .ptr [(.reg "7", "5"), (.reg "3", "entry")]) =
      some (phi10 s p) := by
    rcases edge with ⟨pred, value, -⟩ | ⟨pred, value, -⟩ <;>
      simp [applyInstr, pred, same, evalScalar, value] <;> rfl
  have second : applyInstr (phi10 s p) (some "11")
      (.phi (.i 64) [(.reg "6", "5"), (.reg "1", "entry")]) =
        some ((phi10 s p).set "11" (.word i)) := by
    have keep : (phi10 s p).pred = s.pred := rfl
    rcases edge with ⟨pred, -, index⟩ | ⟨pred, -, index⟩ <;>
      simp [applyInstr, keep, pred, saved, evalScalar, index] <;> rfl
  simp only [runBlock, List.foldl, first, second]
  rfl

set_option maxRecDepth 4096 in
private theorem run_body {s : Rt} {h : Heap} {head p i q x : Nat}
    (get : s.get "0" = some (.word head)) (mem : LinkedHeap h s.mem)
    (load : h.load node p = some (q, x)) (blk : Block)
    (found : fn_seq_list_start.blocks.find? (fun b => b.label == "5") = some blk) :
    runBlock ((header s p i).arrive "9") blk =
      some (body s head p i q, .cbr (.reg "8") "13" "9") := by
  cases found
  have add : applyInstr ((header s p i).arrive "9") (some "6")
      (.binop .add {} 64 (.reg "11") (.int 64 (-1))) =
        some (((header s p i).arrive "9").set "6" (.word (decIndex i))) := rfl
  have next := read (r := ((header s p i).arrive "9").set "6" (.word (decIndex i)))
    (src := "10") (dst := "7") mem load rfl
  have zero : ((((header s p i).arrive "9").set "6" (.word (decIndex i))).set "7"
      (.word q)).get "0" = some (.word head) := by
    rw [get_set_ne _ _ (by decide), get_set_ne _ _ (by decide), get_arrive,
      get_header (by decide) (by decide) (by decide), get]
  have test : applyInstr ((((header s p i).arrive "9").set "6" (.word (decIndex i))).set "7"
        (.word q)) (some "8") (.icmp .eq .ptr (.reg "7") (.reg "0")) =
      some (body s head p i q) := by
    simp only [applyInstr, evalScalar, get_set_self, zero]
    rfl
  simp only [runBlock, List.foldl, add, next, test]

private theorem body_head {s : Rt} {head p i q : Nat} (get : s.get "0" = some (.word head)) :
    ((body s head p i q).arrive "5").get "0" = some (.word head) := by
  unfold body
  rw [get_arrive, get_set_ne _ _ (by decide), get_set_ne _ _ (by decide),
    get_set_ne _ _ (by decide), get_arrive, get_header (by decide) (by decide) (by decide), get]

private theorem leave_header (s : Rt) (p i : Nat) :
    finish (header s p i) .ptr (.cbr (.reg "12") "13" "5") =
      some (.jump (if maskU 64 i == 0 then "13" else "5")) := by
  change some (Exit.jump (if maskU 1 (if maskU 64 i == 0 then 1 else 0) != 0
    then "13" else "5")) = _
  by_cases zero : maskU 64 i = 0 <;> simp [zero] <;> decide

private theorem leave_body (s : Rt) (head p i q : Nat) :
    finish (body s head p i q) .ptr (.cbr (.reg "8") "13" "9") =
      some (.jump (if q == head then "13" else "9")) := by
  change some (Exit.jump (if maskU 1 (if q == head then 1 else 0) != 0 then "13" else "9")) = _
  by_cases last : q = head
  · subst q
    simp
    decide
  · simp [last]
    decide

private theorem ret_node (s : Rt) (p i fuel : Nat) :
    runFn fn_seq_list_start (fuel + 1) ((header s p i).arrive "9") "13" = some (.word p) := by
  rfl

private theorem ret_null (s : Rt) (head p i q fuel : Nat) :
    runFn fn_seq_list_start (fuel + 1) ((body s head p i q).arrive "5") "13" =
      some (.word 0) := by
  rfl

/-- The result for index `k` of a chain of `n` nodes starting at `p`. -/
def Selected (h : Heap) (head p n k v : Nat) : Prop :=
  if k < n then v ≠ head ∧ Executes (listStep node h) p k v else v = 0

private theorem loop_total {h : Heap} {head p n : Nat} (rep : Segment node h head p n)
    (ne : p ≠ head) (i : Nat) (s : Rt) (inc : Incoming s head p i) (mem : LinkedHeap h s.mem)
    (fuel : Nat) (enough : 2 * n + 1 ≤ fuel) :
    ∃ v, runFn fn_seq_list_start fuel s "9" = some (.word v) ∧
      Selected h head p n (maskU 64 i) v := by
  induction rep generalizing i s fuel with
  | nil => exact absurd rfl ne
  | @cons p q x n _ load tail ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
    rw [runFn]
    generalize found : fn_seq_list_start.blocks.find? (fun b => b.label == "9") = blk
    cases blk with
    | none => cases found
    | some blk =>
      have label : blk.label = "9" := by cases found; rfl
      simp only [Option.bind_eq_bind, Option.bind_some, run_header inc blk found,
        show fn_seq_list_start.ret = Ty.ptr from rfl, leave_header, label]
      by_cases first : maskU 64 i = 0
      · simp only [first, beq_self_eq_true, ite_true]
        exact ⟨p, ret_node s p i (k + 1), by simp [Selected, ne, Executes.done]⟩
      have pos : 0 < maskU 64 i := Nat.pos_of_ne_zero first
      simp only [beq_iff_eq, first, ite_false]
      rw [runFn]
      generalize found5 : fn_seq_list_start.blocks.find? (fun b => b.label == "5") = blk5
      cases blk5 with
      | none => cases found5
      | some blk5 =>
        have label5 : blk5.label = "5" := by cases found5; rfl
        simp only [Option.bind_eq_bind, Option.bind_some,
          run_body inc.2.1 mem load blk5 found5,
          show fn_seq_list_start.ret = Ty.ptr from rfl, leave_body, label5]
        by_cases last : q = head
        · simp only [last, beq_self_eq_true, ite_true]
          refine ⟨0, ret_null s head p i head k, ?_⟩
          subst q
          have one : n = 0 := tail.length_unique .nil
          subst n
          have out : ¬ maskU 64 i < 0 + 1 := Nat.not_lt.mpr pos
          simp [Selected, out]
        simp only [beq_iff_eq, last, ite_false]
        have incoming : Incoming ((body s head p i q).arrive "5") head q (decIndex i) :=
          ⟨rfl, body_head inc.2.1, .inr ⟨rfl, rfl, rfl⟩⟩
        obtain ⟨v, done, result⟩ :=
          ih last _ _ incoming mem (k + 1) (by omega)
        refine ⟨v, done, ?_⟩
        rw [decIndex_eq pos] at result
        unfold Selected at result ⊢
        generalize maskU 64 i = j at result pos ⊢
        by_cases inside : j < n + 1
        · have lt : j - 1 < n := Nat.sub_lt_left_of_lt_add pos (Nat.add_comm n 1 ▸ inside)
          rw [ite_eq_left lt] at result
          rw [ite_eq_left inside]
          refine ⟨result.1, ?_⟩
          rw [← Nat.sub_add_cancel (show 1 ≤ j from pos)]
          exact .more (by simp [listStep, load]) result.2
        · have ge : ¬ j - 1 < n := fun lt => inside (by
            have := Nat.add_lt_add_right lt 1
            rwa [Nat.sub_add_cancel (show 1 ≤ j from pos)] at this)
          rw [ite_eq_right ge] at result
          rw [ite_eq_right inside]
          exact result

/-- For every circular list of any length and every index, the function
returns the selected node, or null when the index is past the end. -/
theorem seq_list_start_total {h : Heap} {head first x n : Nat} {m : Mem}
    (root : h.load node head = some (first, x)) (rep : Segment node h head first n)
    (mem : LinkedHeap h m) (i fuel : Nat) (enough : 2 * n + 2 ≤ fuel) :
    ∃ v, runEntry fn_seq_list_start fuel [head, i] { mem := m } = some v ∧
      Selected h head first n (maskU 64 i) v := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
  let s := entryState fn_seq_list_start [head, i] { mem := m }
  let loaded := s.set "3" (.word first)
  let tested := loaded.set "4" (.word (if first == head then 1 else 0))
  have entry : fn_seq_list_start.blocks.find? (fun b => b.label == "entry") =
      some ⟨"entry", [⟨some "3", .load .ptr (.reg "0") 0⟩,
        ⟨some "4", .icmp .eq .ptr (.reg "3") (.reg "0")⟩], .cbr (.reg "4") "13" "9"⟩ := rfl
  have one : applyInstr s (some "3") (.load .ptr (.reg "0") 0) = some loaded :=
    read mem root rfl
  have two : applyInstr loaded (some "4") (.icmp .eq .ptr (.reg "3") (.reg "0")) =
      some tested := rfl
  have leave : finish tested .ptr (.cbr (.reg "4") "13" "9") =
      some (.jump (if first == head then "13" else "9")) := by
    change some (Exit.jump (if maskU 1 (if first == head then 1 else 0) != 0
      then "13" else "9")) = _
    by_cases empty : first = head
    · subst first
      simp
      decide
    · simp [empty]
      decide
  have run : runEntry fn_seq_list_start (k + 2) [head, i] { mem := m } =
      (runFn fn_seq_list_start (k + 1) (tested.arrive "entry")
        (if first == head then "13" else "9")).bind Scalar.concrete := by
    unfold runEntry runEntryValue
    rw [runFn, entry]
    simp only [Option.bind_eq_bind, Option.bind_some, runBlock, List.foldl]
    simp only [s] at one two leave ⊢
    rw [one]
    simp only [two, show fn_seq_list_start.ret = Ty.ptr from rfl, leave, Option.bind_some]
  rw [run]
  by_cases empty : first = head
  · subst first
    have zero : n = 0 := rep.length_unique .nil
    subst n
    simp only [beq_self_eq_true, ite_true]
    exact ⟨0, rfl, by simp [Selected]⟩
  simp only [beq_iff_eq, empty, ite_false]
  have incoming : Incoming (tested.arrive "entry") head first i :=
    ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨v, done, result⟩ := loop_total rep empty i _ incoming mem (k + 1) (by omega)
  exact ⟨v, by rw [done]; rfl, result⟩
/-! ### `seq_hlist_next` -/

/-- The position counter `c` is writable, initialized and holds `k`. -/
def Counter (m : Mem) (c k : Nat) : Prop :=
  m.Wf ∧ ofsOf c + 8 ≤ m.size (blockOf c) ∧ m.loadLE (blockOf c) (ofsOf c) 8 = some k ∧
    m.hasPoison (blockOf c) (ofsOf c) 8 = false ∧ k < 2 ^ 64

/-- The counter shares no byte with a node's next pointer. -/
def Separate (h : Heap) (c : Nat) : Prop :=
  ∀ p q r, h.load node p = some (q, r) →
    Apart (blockOf c) (ofsOf c) 8 (blockOf p) (ofsOf p) 8

/-- One complete call: the returned pointer and the memory it leaves. -/
def Call (head c v : Nat) (m : Mem) (u : Nat) (m' : Mem) : Prop :=
  runEntry fn_seq_hlist_next 1 [v, head, c] { mem := m } = some u ∧
    ∃ st t, runBlock (entryState fn_seq_hlist_next [v, head, c] { mem := m }) next =
      some (st, t) ∧ st.mem = m'

private def bump (k : Nat) := maskU 64 ((BitVec.ofNat 64 k).toNat + 1)

private theorem bump_eq {k : Nat} (small : k < 2 ^ 64) : bump k = (k + 1) % 2 ^ 64 := by
  simp [bump, maskU, Nat.mod_eq_of_lt small]

set_option maxRecDepth 4096 in
/-- `v` is either the start token 1, which reads through `head`, or a node. -/
theorem seq_hlist_next_call {h : Heap} {head c v k q x : Nat} {m : Mem}
    (counter : Counter m c k) (apart : Separate h c) (mem : LinkedHeap h m)
    (load : h.load node (if v == 1 then head else v) = some (q, x)) :
    ∃ m', Call head c v m q m' ∧ Counter m' c ((k + 1) % 2 ^ 64) ∧ LinkedHeap h m' := by
  obtain ⟨wf, size, value, clean, small⟩ := counter
  obtain ⟨m', store⟩ := Mem.storeLE_some (v := bump k) (p := false) wf size
  have spec := Mem.storeLE_spec wf store
  have after : LinkedHeap h m' := by
    intro p q r load
    obtain ⟨raw, read, ok, val⟩ := mem p q r load
    exact ⟨raw, (Mem.loadLE_storeLE_apart wf (apart _ _ _ load) store).trans read,
      (Mem.hasPoison_storeLE_apart wf (apart _ _ _ load) store).trans ok, val⟩
  let s := entryState fn_seq_hlist_next [v, head, c] { mem := m }
  let a := s.set "4" (.word k)
  let b := a.set "5" (.word (bump k))
  let d : Rt := { b with mem := m' }
  let e := d.set "6" (.word (if v == 1 then 1 else 0))
  let f := e.set "7" (.word (if v == 1 then head else v))
  have one : applyInstr s (some "4") (.load (.i 64) (.reg "2") 0) = some a := by
    change (m.loadLE (blockOf c) (ofsOf c) 8).bind (fun y =>
      some (s.set "4" (if m.hasPoison (blockOf c) (ofsOf c) 8
        then .poison else .word (maskU 64 y)))) = _
    simp only [value, clean, Option.bind_some, Bool.false_eq_true, ite_false, maskU,
      Nat.mod_eq_of_lt small, a]
  have two : applyInstr a (some "5") (.binop .add {} 64 (.reg "4") (.int 64 1)) = some b := rfl
  have three : applyInstr b none (.store (.i 64) (.reg "2") (.reg "5") 0) = some d := by
    change (m.storeLE (blockOf c) (ofsOf c) 8 (bump k)).bind (fun new =>
      some { b with mem := new }) = _
    rw [store]
    rfl
  have four : applyInstr d (some "6") (.icmp .eq .ptr (.reg "0") (.int 64 1)) = some e := rfl
  have five : applyInstr e (some "7") (.select (.reg "6") .ptr (.reg "1") (.reg "0")) =
      some f := by
    by_cases token : v = 1
    · subst v
      rfl
    · have no : (v == 1) = false := beq_eq_false_iff_ne.mpr token
      simp only [e, f, no, Bool.false_eq_true, ite_false]
      rfl
  have six : applyInstr f (some "8") (.load .ptr (.reg "7") 0) = some (f.set "8" (.word q)) :=
    read after load (get_set_self _ _ _)
  have run : runBlock s next = some (f.set "8" (.word q), .ret (some (.reg "8"))) := by
    simp only [runBlock, next, List.foldl, one, two, three, four, five, six]
  have out : finish (f.set "8" (.word q)) .ptr (.ret (some (.reg "8"))) =
      some (.done (.word q)) := by
    change ((f.set "8" (.word q)).get "8").bind (fun w => some (Exit.done w)) = _
    rw [get_set_self]
    rfl
  refine ⟨m', ⟨?_, _, _, run, rfl⟩, ?_, after⟩
  · unfold runEntry runEntryValue
    have found : fn_seq_hlist_next.blocks.find? (fun b => b.label == "entry") = some next := rfl
    rw [runFn, found]
    change ((runBlock s next).bind fun result =>
      (finish result.1 .ptr result.2).bind fun
        | .done w => some w
        | .jump t => runFn fn_seq_hlist_next 0 (result.1.arrive "entry") t).bind
          Scalar.concrete = _
    rw [run]
    simp only [Option.bind_some, out, Scalar.concrete]
  · have read := Mem.loadLE_storeLE_same wf store
    rw [bump_eq small] at read
    rw [Nat.mod_eq_of_lt (show (k + 1) % 2 ^ 64 < 2 ^ (8 * 8) from Nat.mod_lt _ (by decide))] at read
    exact ⟨spec.1, (spec.2.2.1 _).symm ▸ size, read,
      Mem.hasPoison_storeLE_same wf (by decide) store, Nat.mod_lt _ (by decide)⟩

/-- `n` successive calls, each fed the pointer the previous one returned. -/
inductive Calls (head c : Nat) : Nat → Nat → Mem → Nat → Mem → Prop where
  | done {v m} : Calls head c 0 v m v m
  | more {n v u w m m1 m'} : Call head c v m u m1 → Calls head c n u m1 w m' →
      Calls head c (n + 1) v m w m'

private theorem walk {h : Heap} {head c p n : Nat} (rep : ListRep node h p n)
    (token : h.load node 1 = none) (apart : Separate h c) :
    ∀ (k : Nat) (m : Mem), Counter m c k → LinkedHeap h m →
      ∃ m', Calls head c n p m 0 m' ∧ Counter m' c ((k + n) % 2 ^ 64) ∧ LinkedHeap h m' := by
  induction rep with
  | nil =>
    intro k m counter mem
    refine ⟨m, .done, ?_, mem⟩
    rw [Nat.add_zero, Nat.mod_eq_of_lt counter.2.2.2.2]
    exact counter
  | @cons p q r n _ load _ _ ih =>
    intro k m counter mem
    have no : (p == 1) = false := beq_eq_false_iff_ne.mpr (by
      rintro rfl
      rw [token] at load
      cases load)
    obtain ⟨m1, call, counted, kept⟩ := seq_hlist_next_call (head := head) (v := p) (q := q)
      (x := r) counter apart mem (by rw [no]; exact load)
    obtain ⟨m', rest, total, final⟩ := ih _ m1 counted kept
    refine ⟨m', .more call rest, ?_, final⟩
    rwa [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1] at total

/-- From the start token, `n + 1` calls walk a whole list of any length `n`,
end at null and advance the position by `n + 1`. The list stays intact. -/
theorem seq_hlist_next_total {h : Heap} {head first x c n k : Nat} {m : Mem}
    (root : h.load node head = some (first, x)) (rep : ListRep node h first n)
    (token : h.load node 1 = none) (apart : Separate h c) (counter : Counter m c k)
    (mem : LinkedHeap h m) :
    ∃ m', Calls head c (n + 1) 1 m 0 m' ∧ Counter m' c ((k + (n + 1)) % 2 ^ 64) ∧
      LinkedHeap h m' := by
  obtain ⟨m1, call, counted, kept⟩ := seq_hlist_next_call (head := head) (v := 1) (q := first)
    (x := x) counter apart mem root
  obtain ⟨m', rest, total, final⟩ := walk rep token apart _ m1 counted kept
  refine ⟨m', .more call rest, ?_, final⟩
  rwa [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1] at total

/-! ### Non-vacuity and rejection -/

/-- Published nodes at the listed addresses, each with one next pointer.
Depth 1 is the remaining length of the last node of a null-terminated list. -/
def heapOf (next : List (Nat × Nat)) : Heap :=
  ⟨fun _ => node, fun _ => .published, fun p => (next.lookup p).map (·, 0), fun _ => 1⟩

/-- A circular list: head 8, one entry at 16. -/
def ring : Heap := heapOf [(8, 16), (16, 8)]
/-- A null-terminated list behind the head 8. -/
def chain : Heap := heapOf [(8, 16), (16, 0)]

def cells (last : UInt8) : Data :=
  ⟨List.replicate 8 0 ++ [16] ++ List.replicate 7 0 ++ [last] ++ List.replicate 7 0,
    List.replicate 24 true, List.replicate 24 false⟩
def ringMem : Mem := ⟨1, [(0, cells 8)]⟩
def chainMem : Mem := ⟨2, [(0, cells 0), (1, ⟨List.replicate 8 0, List.replicate 8 true,
  List.replicate 8 false⟩)]⟩

private theorem two_nodes {q p x y r : Nat} (load : (heapOf [(8, x), (16, y)]).load node p =
    some (q, r)) : (p = 8 ∧ q = x) ∨ (p = 16 ∧ q = y) := by
  by_cases a : p = 8
  · subst p
    change some (x, 0) = some (q, r) at load
    cases load
    exact .inl ⟨rfl, rfl⟩
  by_cases b : p = 16
  · subst p
    change some (y, 0) = some (q, r) at load
    cases load
    exact .inr ⟨rfl, rfl⟩
  simp [heapOf, Heap.load, List.lookup, beq_eq_false_iff_ne.mpr a,
    beq_eq_false_iff_ne.mpr b] at load

private theorem ring_linked : LinkedHeap ring ringMem := by
  intro p q r load
  rcases two_nodes load with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨16, rfl, rfl, rfl⟩
  · exact ⟨8, rfl, rfl, rfl⟩

private theorem chain_linked : LinkedHeap chain chainMem := by
  intro p q r load
  rcases two_nodes load with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨16, rfl, rfl, rfl⟩
  · exact ⟨0, rfl, rfl, rfl⟩

private theorem ring_list : Segment node ring 8 16 1 :=
  .cons (r := 0) (by decide) rfl .nil

example (i : Nat) : ∃ v, runEntry fn_seq_list_start 4 [8, i] { mem := ringMem } = some v ∧
    Selected ring 8 16 1 (maskU 64 i) v :=
  seq_list_start_total (x := 0) rfl ring_list ring_linked i 4 (by decide)

private theorem chain_counter : Counter chainMem (ptrOf 1 0) 0 :=
  ⟨by unfold Mem.Wf; decide, by decide, rfl, rfl, by decide⟩

private theorem chain_separate : Separate chain (ptrOf 1 0) := by
  intro p q r load
  rcases two_nodes load with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact .inl (by decide)

example : ∃ m', Calls 8 (ptrOf 1 0) 2 1 chainMem 0 m' ∧ Counter m' (ptrOf 1 0) 2 ∧
    LinkedHeap chain m' :=
  seq_hlist_next_total (first := 16) (x := 0) (n := 1) (k := 0) rfl
    (.cons (r := 0) (by decide) rfl rfl .nil) rfl chain_separate chain_counter chain_linked

-- A next pointer to an unreadable address is not a list.
example (n : Nat) : ¬ Segment node (heapOf [(8, 16), (16, 32)]) 8 16 n := by
  intro rep
  cases rep with
  | cons _ load tail =>
    rcases two_nodes load with ⟨h, -⟩ | ⟨-, rfl⟩
    · exact absurd h (by decide)
    cases tail with
    | cons _ load' =>
      rcases two_nodes load' with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

-- A cycle that avoids the head has no finite derivation.
example (n : Nat) : ¬ Segment node (heapOf [(8, 16), (16, 16)]) 8 16 n := by
  induction n with
  | zero => intro rep; cases rep
  | succ n ih =>
    intro rep
    cases rep with
    | cons _ load tail =>
      rcases two_nodes load with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h (by decide)
      exact ih tail

-- The length is exact, so one node more or less is refused.
example : ¬ Segment node ring 8 16 0 := fun rep => nomatch (rep.length_unique ring_list)
example : ¬ Segment node ring 8 16 2 :=
  fun rep => absurd (rep.length_unique ring_list) (by decide)

-- Index 0 is the entry and index 1 is past the end, not the reverse.
example : ¬ Selected ring 8 16 1 0 0 := fun h => by
  have step : Executes (listStep node ring) 16 0 0 := h.2
  cases step
example : ¬ Selected ring 8 16 1 1 16 := fun h => absurd (show (16 : Nat) = 0 from h) (by decide)

#guard runEntry fn_seq_list_start 4 [8, 0] { mem := ringMem } == some 16
#guard runEntry fn_seq_list_start 4 [8, 1] { mem := ringMem } == some 0
-- Unreadable memory and a cycle that avoids the head give no result.
#guard (runEntry fn_seq_list_start 100 [8, 0] { mem := Mem.empty }).isNone
#guard (runEntry fn_seq_list_start 100 [8, 1000]
  { mem := ⟨1, [(0, cells 16)]⟩ }).isNone
#guard runEntry fn_seq_hlist_next 1 [1, 8, ptrOf 1 0] { mem := chainMem } == some 16
#guard runEntry fn_seq_hlist_next 1 [16, 8, ptrOf 1 0] { mem := chainMem } == some 0
#guard (runEntry fn_seq_hlist_next 1 [32, 8, ptrOf 1 0] { mem := chainMem }).isNone

run_meta do
  let bad := Klean.badAxiomsOf (← Lean.getEnv)
    [``seq_list_start_total, ``seq_hlist_next_call, ``seq_hlist_next_total,
     ``ring_linked, ``chain_linked, ``chain_counter, ``chain_separate]
  unless bad.isEmpty do throwError "unexpected axioms: {bad}"

end SeqTraversal
