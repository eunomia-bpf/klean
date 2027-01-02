import Solver.Certificate.CounterTransfer

/-! Negative soundness tests for `CounterTransfer.accepts` and
`Route.check`, the lock-order gates that `transfer` and `Route.sound`
consume: a tampered control-flow graph — a missing edge, a release
without an acquire, actions in the wrong order, a wrong key, or a
route that does not start at the entry or does not follow edges — must
be rejected, while the untampered two-block graph is accepted. Each
rejection is a kernel computation paired with the untampered case, so a
checker that rejected everything (or accepted everything) fails. -/

open Solver.Certificate.CounterTransfer Klean.Flow

-- Entry bans, acquires, then releases the key; the destination returns.
private def goodCfg : Cfg where
  n := 2
  entry := 0
  edges := [(0, 1)]
  actions := [(0, "ban:k"), (0, "acq:k"), (0, "rel:k"), (1, "ret")]

example : accepts goodCfg 1 "k" = true := by decide +kernel

-- The destination must be a distinct exit reachable by an edge.
example : accepts goodCfg 0 "k" = false := by decide +kernel
example : accepts goodCfg 2 "k" = false := by decide +kernel
example : accepts (⟨2, 0, [], goodCfg.actions⟩ : Cfg) 1 "k" = false := by decide +kernel
example : accepts (⟨2, 0, [(1, 0)], goodCfg.actions⟩ : Cfg) 1 "k" = false := by decide +kernel
-- A destination without `ret` is not an exit.
example : accepts (⟨2, 0, [(0, 1)],
    [(0, "ban:k"), (0, "acq:k"), (0, "rel:k")]⟩ : Cfg) 1 "k" = false := by decide +kernel
-- The entry must lie inside the graph.
example : accepts (⟨2, 2, [(0, 1)], goodCfg.actions⟩ : Cfg) 1 "k" = false := by decide +kernel

-- The entry action list is exact: reordering, dropping the release,
-- or acquiring a different key than the one released all fail.
example : accepts (⟨2, 0, [(0, 1)],
    [(0, "acq:k"), (0, "ban:k"), (0, "rel:k"), (1, "ret")]⟩ : Cfg) 1 "k" = false := by decide +kernel
example : accepts (⟨2, 0, [(0, 1)],
    [(0, "ban:k"), (0, "acq:k"), (1, "ret")]⟩ : Cfg) 1 "k" = false := by decide +kernel
example : accepts (⟨2, 0, [(0, 1)],
    [(0, "ban:k"), (0, "acq:other"), (0, "rel:k"), (1, "ret")]⟩ : Cfg) 1 "k" = false := by decide +kernel
example : accepts (⟨2, 0, [(0, 1)],
    [(0, "ban:k"), (0, "acq:k"), (0, "rel:other"), (1, "ret")]⟩ : Cfg) 1 "k" = false := by decide +kernel
-- A duplicate acquire is not the ban/acquire/release triple.
example : accepts (⟨2, 0, [(0, 1)],
    [(0, "ban:k"), (0, "acq:k"), (0, "acq:k"), (0, "rel:k"), (1, "ret")]⟩ : Cfg) 1 "k" = false := by decide +kernel
-- The destination action list is exactly `ret`; an extra acquire fails.
example : accepts (⟨2, 0, [(0, 1)],
    [(0, "ban:k"), (0, "acq:k"), (0, "rel:k"), (1, "ret"), (1, "acq:k")]⟩ : Cfg) 1 "k" = false := by decide +kernel
-- Actions must sit on the entry block, not only on the destination.
example : accepts (⟨2, 0, [(0, 1)],
    [(1, "ban:k"), (1, "acq:k"), (1, "rel:k"), (1, "ret")]⟩ : Cfg) 1 "k" = false := by decide +kernel
-- The key checked is the key named, in either direction.
example : accepts goodCfg 1 "other" = false := by decide +kernel

-- A route splitting the walk at the entry/destination boundary projects
-- to the accepted graph.
example : (Route.mk [0] [1]).check goodCfg "k" = true := by decide +kernel
-- The route must start at the entry and follow edges.
example : (Route.mk [] [1]).check goodCfg "k" = false := by decide +kernel
example : (Route.mk [1] [0]).check goodCfg "k" = false := by decide +kernel
example : (Route.mk [0] []).check goodCfg "k" = false := by decide +kernel
example : (Route.mk [0, 1, 0] []).check goodCfg "k" = false := by decide +kernel
example : (Route.mk [0, 0] []).check goodCfg "k" = false := by decide +kernel
example : (Route.mk [] []).check goodCfg "k" = false := by decide +kernel
-- Keeping the release in the `before` half leaves the projected
-- destination without its `ret`.
example : (Route.mk [0] [0]).check goodCfg "k" = false := by decide +kernel
example : (Route.mk [0] [1]).check goodCfg "other" = false := by decide +kernel
