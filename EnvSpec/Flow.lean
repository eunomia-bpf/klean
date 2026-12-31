import Solver.Flow

/-!
Resource guards for projected calls and assembly sites. A guard observes the
state before a transition. It does not consume or reorder any held kind.
-/
namespace EnvSpec.Flow
open Klean.Flow

def permits (held : List String) (action : String) : Bool :=
  match action.toList with
  | 'r' :: 'e' :: 'q' :: ':' :: kind => held.contains (String.ofList kind)
  | 'b' :: 'a' :: 'n' :: ':' :: kind => !(held.contains (String.ofList kind))
  | _ => true

def guardsHold (held : List String) : List String → Bool
  | [] => true
  | a :: rest =>
    permits held a &&
      match balanceStepK held a with
      | some next => guardsHold next rest
      | none => false

def check (cfg : Cfg) (inv : Inv) (entry exit : List String) : Bool :=
  checkInvE cfg inv entry exit &&
  (List.range cfg.n).all fun b =>
    match invAt inv b with
    | none => true
    | some held => guardsHold held (actionsAt cfg b)

def walkGuards (cfg : Cfg) : List Nat → List String → Bool
  | [], _ => true
  | b :: bs, held =>
    guardsHold held (actionsAt cfg b) &&
      match blockEffect held (actionsAt cfg b) with
      | some next => walkGuards cfg bs next
      | none => false

/-- Every guard holds at its position along every finite walk, loops included.
The same certificate supplies the balance and exit guarantees of checkInvE. -/
theorem check_sound {cfg : Cfg} {inv : Inv} {entry exit : List String}
    (ok : check cfg inv entry exit = true) :
    checkInvE cfg inv entry exit = true ∧
    ∀ (b : Nat) (bs : List Nat) (held : List String),
      WalkFrom cfg b bs → b < cfg.n → invAt inv b = some held →
      walkGuards cfg bs held = true := by
  unfold check at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨base, guards⟩ := ok
  have block {b : Nat} {held : List String} (hn : b < cfg.n)
      (hb : invAt inv b = some held) : guardsHold held (actionsAt cfg b) = true := by
    simpa only [hb] using List.all_eq_true.mp guards b (List.mem_range.mpr hn)
  refine ⟨base, ?_⟩
  intro b bs held walk
  induction walk generalizing held with
  | here b =>
    intro hn hb
    obtain ⟨valid, _⟩ := checkInvE_mem cfg inv entry exit base b hn
    obtain ⟨_, next, effect⟩ := blockOk_effect cfg inv b held hb valid
    simp [walkGuards, block hn hb, effect]
  | @step b dst rest edge _ ih =>
    intro hn hb
    obtain ⟨_, next, effect, state⟩ := checkInvE_step cfg inv entry exit base b dst hn hb edge
    obtain ⟨_, _, _, shape⟩ := checkInvE_mem cfg inv entry exit base b hn
    rw [walkGuards, block hn hb, effect]
    simpa using ih next (shape_bounds cfg shape edge) state

end EnvSpec.Flow
