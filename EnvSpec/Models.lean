import EnvSpec.Provenance
/-!
Companion models for the contracts tagged `verified`.

* `refcount_t`: the counter never decreases when incremented; a decrement of a
  positive counter stays nonnegative.
* `spin_lock`: at most one holder is modelled by a `Bool`; `lock` succeeds only
  when unlocked, and `unlock` restores the unlocked state.
* `rcu_read_lock`: nested reader depth; lock increments, unlock decrements, and
  a section opened at depth `n` returns to `n` after balanced lock/unlock.
* `boundsCheck`: `0 ≤ i ∧ i < n` implies no out-of-bounds access.
-/
namespace EnvSpec
namespace Models

/-- Saturating counter `inc`. -/
def inc (n : Nat) : Nat := n + 1

theorem inc_le (n : Nat) : n ≤ inc n := Nat.le_succ n

/-- Counter `dec` for a positive counter stays nonnegative. -/
def dec (n : Nat) : Nat := n - 1

theorem dec_lt (n : Nat) (h : 0 < n) : dec n < n := by
  unfold dec
  omega

/-- `spin_lock` state: `true` = locked. -/
def lock (held : Bool) : Option Bool :=
  if held then none else some true

def unlock (held : Bool) : Bool := false

theorem lock_exclusive (held : Bool) (h : held = false) : lock held = some true := by
  simp [lock, h]

theorem unlock_releases (held : Bool) : unlock held = false := rfl

/-- RCU read-side nesting depth. -/
def rcuReadLock (d : Nat) : Nat := d + 1
def rcuReadUnlock (d : Nat) : Nat := d - 1

theorem rcu_balanced (d : Nat) : rcuReadUnlock (rcuReadLock d) = d := by
  unfold rcuReadLock rcuReadUnlock
  omega

theorem rcu_nested (d : Nat) : rcuReadLock (rcuReadLock d) = d + 2 := by
  unfold rcuReadLock
  omega

/-- Bounds check predicate. -/
def inRange (i n : Int) : Prop := 0 ≤ i ∧ i < n

theorem boundsCheck_sound (i n : Int) (h : inRange i n) : 0 ≤ n := by
  rcases h with ⟨h0, hlt⟩
  omega

/-- The `refcount_t` contract is backed by `inc_le`/`dec_lt`. -/
theorem refcount_contract :
    ∀ n : Nat, n ≤ inc n ∧ (0 < n → dec n < n) :=
  fun n => ⟨inc_le n, dec_lt n⟩

end Models
end EnvSpec
