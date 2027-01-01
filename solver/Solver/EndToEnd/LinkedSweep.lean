/-
  Solver.EndToEnd.LinkedSweep — Propose a `LinkedText` table for every function
  symbol of a linked image and render it as a Lean file for kernel checking.

  Nothing here is trusted: a proposal counts only once `LinkedText.check`
  accepts it inside the generated file.
-/
import Solver.EndToEnd.LinkedText
import Solver.Machine.Symbols
import Std.Data.HashMap
import Std.Data.HashSet

namespace Solver.EndToEnd.LinkedSweep
open Solver.Machine.Image Solver.Machine.Arch Solver.EndToEnd.LinkedText

def bytesAt (img : Image) (a : Nat) : List UInt8 :=
  match find img a with
  | none => []
  | some g => ((List.range 15).takeWhile fun j => g.covers (a + j)).map fun j => g.byte (a + j)

inductive Rejection where
  | undecoded
  | effect (op : String)
  | unbacked
  | large

/-- Follow direct successors from `work`, decoding each new address once. -/
def collect (img : Image) : Nat → List Nat → Std.HashSet Nat → Table → Except Rejection Table
  | _, [], _, acc => .ok acc.reverse
  | 0, _ :: _, _, _ => .error .large
  | fuel + 1, a :: work, seen, acc =>
    if seen.contains a then collect img (fuel + 1) work seen acc
    else
      let bs := bytesAt img a
      if bs.isEmpty then .error .unbacked else
      match Decode.decode bs with
      | none => .error .undecoded
      | some i =>
        if !quiet i.op then .error (.effect ((reprStr i.op).takeWhile (!·.isWhitespace)).toString)
        else
          let next := (successors (BitVec.ofNat 64 a) i).map (·.toNat)
          collect img fuel (next ++ work) (seen.insert a) ((a, bs.take i.len) :: acc)
  termination_by fuel work => (fuel, work.length)

structure Report where
  entries : Nat := 0
  accepted : List (Nat × Table) := []
  undecoded : Nat := 0
  effects : Std.HashMap String Nat := ∅
  unbacked : Nat := 0
  large : Nat := 0

/-- One proposal per distinct function address. -/
def sweep (img : Image) (entries : List Nat) (limit : Nat) : Report :=
  let distinct := (entries.foldl (·.insert ·) (∅ : Std.HashSet Nat)).toList.mergeSort
  distinct.foldl (init := { entries := distinct.length }) fun r a =>
    match collect img limit [a] ∅ [] with
    | .ok t =>
      if check t a then { r with accepted := (a, t) :: r.accepted }
      else { r with large := r.large + 1 }
    | .error .undecoded => { r with undecoded := r.undecoded + 1 }
    | .error (.effect op) =>
      { r with effects := r.effects.insert op (r.effects.getD op 0 + 1) }
    | .error .unbacked => { r with unbacked := r.unbacked + 1 }
    | .error .large => { r with large := r.large + 1 }

private def renderEntry (e : Entry) : String :=
  s!"({e.1}, [{", ".intercalate (e.2.map fun b => toString b.toNat)}])"

/-- A Lean file in which the kernel checks each accepted table, applies the
soundness theorem to it and audits the axioms of the result. -/
def render (accepted : List (Nat × Table)) : String :=
  let one (p : Nat × Table) :=
    s!"def t{p.1} : Table := [{", ".intercalate (p.2.map renderEntry)}]\n\
       theorem c{p.1} : check t{p.1} {p.1} = true := by decide +kernel\n\
       theorem s{p.1} : Closed t{p.1} {p.1} := sound c{p.1}\n"
  let names := ", ".intercalate (accepted.map fun p => s!"``s{p.1}")
  "import Solver.AxiomGate\nimport Solver.EndToEnd.LinkedText\n\
   set_option maxRecDepth 100000\n\
   open Solver.EndToEnd.LinkedText\n\n" ++
  "\n".intercalate (accepted.map one) ++
  s!"\nrun_cmd do\n  let names : List Lean.Name := [{names}]\n  \
     let bad := Klean.badAxiomsOf (← Lean.getEnv) names\n  \
     unless bad.isEmpty do throwError m!\"bad axioms: \{bad}\"\n  \
     Lean.logInfo m!\"closed linked functions: \{names.length}\"\n"

end Solver.EndToEnd.LinkedSweep
