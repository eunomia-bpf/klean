import Solver.EndToEnd.PreemptionClosure

open Solver.Core Solver.EndToEnd.LinkedBlock Solver.EndToEnd.PreemptionClosure

-- An unmodified caller fragment rules out a changed counter.
example {P : Platform} (s t : MachineState P) (addr width : Nat)
    (changed : counter addr width t.memory ≠ counter addr width s.memory) :
    ¬ (Solver.Iris.StateInterp (counter addr width) s ~~>
      Solver.Iris.StateInterp (counter addr width) t) :=
  fun upd => changed (Solver.Iris.agreement _ upd)

-- Read the return delta from the checked summary on the concrete machine.
example {p : Platform} {i : CpuId} {s t : State p} {pc : Nat}
    (ok : Balanced pc i s) (path : Reachable (machine p i true) s t)
    (done : code t i = []) (live : (cpu t i).stopped = false) (addr width : Nat) :
    counter addr width t.memory = counter addr width s.memory := by
  have safe : Solver.Resource.Safe summary (counter addr width s.memory)
      (observe pc i (counter addr width) t) := (ok addr width).1.reachPost t path
  obtain ⟨d, mem, eq⟩ := safe.returned (by simp [observe, done, live])
  simp [summary] at mem
  simp [observe, mem] at eq
  omega

-- A fault on the last transfer cannot witness a successful return.
example {p : Platform} (i : CpuId) (s : State p) (pc : Nat)
    (read : PhysicalMemory → Nat) (fault : (cpu s i).stopped = true) :
    (observe pc i read s).stack ≠ [] := by
  simp [observe, fault]
