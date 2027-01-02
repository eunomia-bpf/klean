import Solver.Flow.AccessOrder
import Solver.Flow.ReadOnly

open Klean.Llvm Solver.EndToEnd

def intrinsicCall (name : String) (ret : Option Ty) : Fn :=
  { name := "hinted", params := [("p", .ptr)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := ret.map fun _ => "a",
                   body := .call { callee := .fn name, args := [.int 32 0], ret } }],
        term := .ret none }] }

theorem query_excludes : ReadOnly.VerifiedReturning (intrinsicCall "llvm.returnaddress" (some .ptr)) :=
  ReadOnly.verifiedReturning (by decide +kernel)

theorem query_ordered :
    AccessOrder.VerifiedReturning (intrinsicCall "llvm.returnaddress" (some .ptr)) :=
  AccessOrder.verifiedReturning (m := []) (by decide +kernel)

theorem trap_excludes : ReadOnly.VerifiedReturning (intrinsicCall "llvm.trap" none) :=
  ReadOnly.verifiedReturning (by decide +kernel)

theorem register_excludes :
    ReadOnly.VerifiedReturning (intrinsicCall "llvm.read_register.i64" (some (.i 64))) :=
  ReadOnly.verifiedReturning (by decide +kernel)

theorem register_ordered :
    AccessOrder.VerifiedReturning (intrinsicCall "llvm.write_register.i64" none) :=
  AccessOrder.verifiedReturning (m := []) (by decide +kernel)

/- The machine without returns still rejects the call. Writing intrinsics and
unlisted names stay excluded. -/
example : ReadOnly.check (intrinsicCall "llvm.trap" none) = false := by decide +kernel
example : ReadOnly.checkReturning (intrinsicCall "llvm.memset.p0.i64" none) = false := by
  decide +kernel
example : ReadOnly.checkReturning (intrinsicCall "llvm.va_start.p0" none) = false := by
  decide +kernel
example : ReadOnly.checkReturning (intrinsicCall "llvm.trapezoid" none) = false := by
  decide +kernel
example : ReadOnly.check (intrinsicCall "llvm.write_register.i64" none) = false := by
  decide +kernel
example : ReadOnly.checkReturning (intrinsicCall "llvm.write_register.i128" none) = false := by
  decide +kernel
example : AccessOrder.check (intrinsicCall "llvm.memset.p0.i64" none) [] true = false := by
  decide +kernel
