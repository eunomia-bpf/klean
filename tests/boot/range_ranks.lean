import Solver.EndToEnd.LinkedRange

/-! The reverse-graph rank search against the synchronous wave iteration, on
every short program over a small instruction alphabet, and on fixed cases. -/
open Solver.EndToEnd Solver.EndToEnd.LinkedRange

private def waves (e : Extent) (g : LinkedGraph.Table) : List Nat := Id.run do
  let mut ns := List.replicate g.length 0
  for k in [:g.length] do
    let r := ranks g ns
    ns := (LinkedGraph.decoded g).map fun (addr, next, op) =>
      if r addr != 0 then r addr else
      match op with
      | none => 0
      | some a => if successors e (fun dst => r dst != 0) next a then k+1 else 0
  return ns

private abbrev Code := List (List (BitVec 8))

private def nop : List (BitVec 8) := [0x90]
private def ret : List (BitVec 8) := [0xc3]
private def jmp (d : BitVec 8) : List (BitVec 8) := [0xeb, d]
private def je (d : BitVec 8) : List (BitVec 8) := [0x74, d]

private def graph (xs : Code) := LinkedGraph.layout 0x1000 xs
private def extent (xs : Code) : Extent := ⟨0x1000, xs.flatten.length⟩
private def search (xs : Code) := propose (extent xs) (graph xs)

/-- Self and backward edges, equal branch targets, targets outside the extent or
inside an instruction, and an instruction which does not decode. -/
private def alphabet : Code :=
  [nop, ret, jmp 0, jmp 0xfe, jmp 0xfc, jmp 1, jmp 2, jmp 0x40,
   je 0, je 0xfe, je 0xfc, je 1, je 2, [0x06]]

private def programs : Nat → List Code
  | 0 => [[]]
  | n+1 => (programs n).flatMap fun xs => alphabet.map (· :: xs)

private def agrees (xs : Code) : Bool :=
  let ns := search xs
  ns == waves (extent xs) (graph xs) &&
  -- `checkRanks` also rejects every table with a failed decode.
  checkRanks (extent xs) (graph xs) (ranks (graph xs) ns) ==
    (LinkedGraph.decoded (graph xs)).all (·.2.2.isSome)

#guard (List.range 5).all fun n => (programs n).all agrees

-- A chain through an internal jump, and both successors of a branch.
#guard search [jmp 1, ret, nop, jmp 0xfc] = [4, 1, 3, 2]
#guard search [je 1, ret, nop, ret] = [3, 1, 2, 1]
-- A reachable cycle gets no entry rank; an unreachable one is ignored.
#guard search [jmp 0xfe] = [0]
#guard search [nop, je 0xfd, ret] = [0, 0, 1]
#guard search [jmp 2, jmp 0xfe, ret] = [2, 0, 1]
-- A jump out of the extent ends the range; falling off the end does not.
#guard search [jmp 0x40] = [1]
#guard search [nop] = [0]
