import Solver.CallGraph.ObjectFrame

open Klean.Llvm Klean.Llvm.Symbolic Solver.CallGraph.ObjectFrame

private def plan : Reader.Plan := ⟨"p", false, [(2, 16)]⟩
private def body : List Stmt := [
  ⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 2⟩]⟩,
  ⟨some "v", .load (.i 16) (.reg "q") 2⟩,
  ⟨some "z", .zext 16 32 (.reg "v")⟩]

private def fn (code : List Stmt) : Fn :=
  ⟨"read", [("p", .ptr)], .i 32, [⟨"entry", code, .ret (some (.reg "z"))⟩], false⟩

private def call : Klean.Llvm.Call :=
  ⟨.fn "read", [.reg "actual"], some (.i 32), false⟩

example : ReaderPath [] plan (fn body) := reader (by decide +kernel)
example : Invokes [] plan (fn body) (some "out") call :=
  invoke (by decide +kernel) rfl rfl rfl (by decide +kernel)

/- Store a field, then copy its bytes into a separate range. -/
private def start : Rt :=
  { mem := (Mem.empty.alloc 8).1, privateBlocks := [1],
    regs := [("src", .word (ptrOf 1 3)), ("actual", .word (ptrOf 1 1))] }

private def prepared : Option Rt := do
  let r ← applyInstr start none (.store (.i 16) (.reg "src") (.int 16 513) 1)
  let bytes ← r.mem.loadLE 1 3 2
  let mem ← r.mem.storeLE 1 5 2 bytes
  return { r with mem }

private def caller := prepared.getD start
private def prog (n : String) := if n = "read" then some (fn body) else none

/- The actual pointer is interior. The continuation reloads the original
field and retains the separate copy after executing the callee. -/
example : ∃ depth, Call.Body prog (Call.linked prog (fun _ _ => caller) (depth + 1))
    caller [⟨some "out", .call call⟩, ⟨some "after", .load (.i 16) (.reg "src") 1⟩]
    (fun t => t.get "after" = some (.word 513) ∧ t.mem.loadLE 1 5 2 = some 513) := by
  have use : Invokes [] plan (fn body) (some "out") call :=
    invoke (by decide +kernel) rfl rfl rfl (by decide +kernel)
  refine use prog (fun _ _ => caller) caller [ptrOf 1 1] (ptrOf 1 1)
    (by intro n g h; contradiction) rfl rfl rfl ?_ ⟨rfl, by decide +kernel, rfl⟩ _ _ ?_
  · refine ⟨by decide +kernel, ?_⟩
    intro d w field
    simp [plan] at field
    obtain ⟨rfl, rfl⟩ := field
    decide +kernel
  · intro depth x _
    exact ⟨rfl, _, rfl, rfl, rfl⟩

private def slot : Region := ⟨.stack 0, 3, 2⟩
example : Write.apart slot (.field ⟨.stack 0, 5, 2⟩) = true := by decide +kernel
example : Write.apart slot (.field ⟨.stack 0, 4, 2⟩) = false := by decide +kernel
example : Write.apart slot (.field slot) = false := by decide +kernel

/- A different displacement, a shadowed root, a write and a pointer
passed through a scalar import must all fail the checker. -/
example : Reader.check [] { plan with fields := [(1, 16)] } (fn body) = false := by decide +kernel
example : Reader.check [] plan (fn (⟨some "p", .zext 8 64 (.int 8 0)⟩ :: body)) = false := by
  decide +kernel
example : Reader.check [] plan (fn (body ++ [⟨none, .store (.i 16) (.reg "q") .null 1⟩])) =
    false := by decide +kernel
private def sink : Fn := ⟨"sink", [("a", .ptr)], .void, [⟨"entry", [], .ret none⟩], false⟩
example : Reader.check [sink] plan
    (fn (body ++ [⟨none, .call ⟨.fn "sink", [.reg "p"], none, false⟩⟩])) = false := by
  decide +kernel

example : ¬ Reader.Ready plan start.mem (ptrOf 1 1) := by
  intro h
  have load := (h.2 2 16 (by simp [plan])).2.2.1
  contradiction

private def writer : Fn := ⟨"write", [], .void,
  [⟨"entry", [⟨none, .store (.i 8) (.glob "g") .null 1⟩], .ret none⟩], false⟩
example : Reader.check [writer] plan
    (fn (body ++ [⟨none, .call ⟨.fn "write", [], none, false⟩⟩])) = false := by
  decide +kernel

/- An overlapping poisoned byte invalidates the contract even though
the little-endian load can still read all its bytes. -/
private def damaged := (caller.mem.storeLE 1 4 1 0 true).getD caller.mem
example : damaged.loadLE 1 3 2 = some 1 := by decide +kernel
example : ¬ Reader.Ready plan damaged (ptrOf 1 1) := by
  intro h
  have clean := (h.2 2 16 (by simp [plan])).2.2.2
  contradiction

example : comparePtr caller.ptrOrder .eq (ptrOf 1 1) (ptrOf 2 1) = false := by decide +kernel
