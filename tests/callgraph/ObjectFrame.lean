import Solver.CallGraph.ObjectFrame

open Solver.CallGraph.ObjectFrame

private def slot : Region := ⟨.stack 0, 8, 8⟩
private def accepts (writes : List Write) (extent := 16) :=
  check [.field 3 slot extent writes, .arg 5] ⟨[3, 5], [], [5, 3]⟩

-- Adjacent fields, another activation, and shared writes may all occur.
#guard accepts [.field ⟨.stack 0, 0, 8⟩, .field ⟨.stack 1, 8, 8⟩, .shared]
#guard !accepts [.field ⟨.stack 0, 7, 2⟩]
#guard !accepts [.field ⟨.stack 0, 15, 1⟩]
#guard !accepts [] 15
#guard !Write.apart ⟨.heap 0, 8, 8⟩ .shared
#guard !Write.apart ⟨.global 1, 8, 8⟩ .shared
#guard !check [.arg 3, .arg 5] ⟨[3], [], [3]⟩
#guard !check [.arg 3, .arg 5] ⟨[3, 5], [], [3]⟩

-- Recursive forwarding may revisit the root, but all originating inputs
-- must survive flattening, including duplicate and guarded alternatives.
private def ports : List Port :=
  [⟨[], [0, 1, 2]⟩, ⟨[.field 3 slot 16 [.shared]], [2]⟩, ⟨[.installed 5, .arg 3], []⟩]

example : Routed ports ⟨[3, 5, 3], [], [3, 5]⟩ := route (by decide +kernel)
#guard !checkPorts ports ⟨[3, 3], [], [3]⟩
#guard !checkPorts [⟨[.arg 3], [1]⟩] ⟨[3], [], [3]⟩
#guard !checkPorts [⟨[], []⟩, ⟨[.arg 3], []⟩] ⟨[3], [], [3]⟩
#guard !checkPorts [⟨[.field 3 slot 16 [.field slot]], [0]⟩] ⟨[3], [], [3]⟩
