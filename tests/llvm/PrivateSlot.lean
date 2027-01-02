import Solver.EndToEnd.PrivateSlot

open Klean.Llvm Solver.EndToEnd

def stmt (result : Option String) (body : Instr) : Stmt := { result, body }

def one (body : List Stmt) : Fn :=
  { name := "slot", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry", body, term := .ret none }] }

/-- A spill and reload of a local around a shared load. -/
def local_ : Fn := one [
  stmt (some "x") (.alloca (.i 32) none),
  stmt (some "v") (.load (.i 32) (.reg "p") 4),
  stmt none (.store (.i 32) (.reg "x") (.reg "v") 4),
  stmt (some "w") (.load (.i 32) (.reg "x") 4)]

example : ReadOnly.check local_ = false := by decide +kernel
theorem local_excludes : PrivateSlot.WritesExcluded PrivateSlot.machine
    (fun st => ReadOnly.accepts st) local_ :=
  PrivateSlot.readOnly_verified (by decide +kernel)

/- The reload follows a store, but no shared one. -/
example : AccessOrder.check local_ [] = false := by decide +kernel
theorem local_ordered : PrivateSlot.ReadsFirst PrivateSlot.machine local_ :=
  PrivateSlot.readsFirst_verified (m := []) (by decide +kernel)

/- A slot whose address is stored, passed to a call or offset is shared. -/
def escaping (last : Instr) : Fn := one [
  stmt (some "x") (.alloca (.i 32) none),
  stmt none (.store (.i 32) (.reg "x") (.int 32 0) 4),
  stmt none last]

example : PrivateSlot.readOnly (escaping (.store .ptr (.reg "p") (.reg "x") 8)) = false := by
  decide +kernel
example : PrivateSlot.readOnly
    (escaping (.call { callee := .fn "external", args := [.reg "x"], ret := none })) = false := by
  decide +kernel
example : PrivateSlot.readOnly (escaping (.gep (.i 32) (.reg "x") [])) = false := by
  decide +kernel

/- A register that is also a parameter or defined twice is no slot. -/
example : PrivateSlot.readOnly (one [stmt none (.store (.i 32) (.reg "p") (.int 32 0) 4),
    stmt (some "p") (.alloca (.i 32) none)]) = false := by decide +kernel
example : PrivateSlot.readOnly (one [stmt (some "x") (.alloca (.i 32) none),
    stmt (some "x") (.load .ptr (.reg "p") 8),
    stmt none (.store (.i 32) (.reg "x") (.int 32 0) 4)]) = false := by decide +kernel

/- A store through an argument is still a shared write. -/
example : PrivateSlot.readOnly (one [stmt (some "x") (.alloca (.i 32) none),
    stmt none (.store (.i 32) (.reg "p") (.int 32 0) 4)]) = false := by decide +kernel

/- Lifetime markers on a slot are slot steps. A call is returning work, so the
two functions differ only in which machine covers them. -/
def marker (name : String) (p : String) : Stmt :=
  stmt none (.call { callee := .fn name, args := [.reg p], ret := none })

def framed : Fn := one [
  stmt (some "x") (.alloca (.i 32) none),
  marker "llvm.lifetime.start.p0" "x",
  stmt none (.store (.i 32) (.reg "x") (.int 32 0) 4),
  marker "llvm.lifetime.end.p0" "x"]

example : ReadOnly.check framed = false := by decide +kernel
theorem framed_excludes : PrivateSlot.WritesExcluded PrivateSlot.machine
    (fun st => ReadOnly.accepts st) framed :=
  PrivateSlot.readOnly_verified (by decide +kernel)
theorem framed_excludes_returning : PrivateSlot.WritesExcluded PrivateSlot.returning
    (fun st => ReadOnly.acceptsReturning st) framed :=
  PrivateSlot.readOnly_verifiedReturning (by decide +kernel)

/- A marker does not hide an escape, and a marker on another pointer stays. -/
example : PrivateSlot.readOnly (one [stmt (some "x") (.alloca (.i 32) none),
    marker "llvm.lifetime.start.p0" "x", marker "external" "x"]) = false := by decide +kernel
example : PrivateSlot.readOnly (one [marker "llvm.lifetime.start.p0" "p"]) = false := by
  decide +kernel

/- Only the two marker intrinsics are slot steps; a near match is a use of the
slot, with or without the older size argument on the real marker. -/
example : PrivateSlot.readOnly (one [stmt (some "x") (.alloca (.i 32) none),
    marker "llvm.lifetime.startup" "x"]) = false := by decide +kernel
example : PrivateSlot.readOnly (one [stmt (some "x") (.alloca (.i 32) none),
    stmt none (.call { callee := .fn "llvm.lifetime.start.p0",
                       args := [.int 64 4, .reg "x"], ret := none })]) = true := by
  decide +kernel

/- At a slot marker the returning machine has no external-return step, while an
ordinary external call still has one. -/
example : PrivateSlot.slotAccess framed (marker "llvm.lifetime.start.p0" "x") = true := by
  decide +kernel
example : Klean.Llvm.Effect.localCall
    { callee := .fn "external", args := [.reg "p"], ret := none } = false := by decide +kernel
