import Klean.Flow
open Klean.Flow

-- balanced diamond: acquire at entry, release on both arms before ret
def okCfg : Cfg :=
  { n := 3, entry := 0, edges := [(0, 1), (0, 2)],
    actions := [(0, "acquire"), (1, "release"), (1, "ret"),
                (2, "release"), (2, "ret")] }
-- leak on one arm
def leakCfg : Cfg :=
  { n := 3, entry := 0, edges := [(0, 1), (0, 2)],
    actions := [(0, "acquire"), (1, "release"), (1, "ret"), (2, "ret")] }
-- double release
def badCfg : Cfg :=
  { n := 2, entry := 0, edges := [(0, 1)],
    actions := [(0, "release"), (1, "ret")] }

#eval (guarded okCfg)
#eval (balanced okCfg)
#eval (!guarded badCfg)
#eval (!balanced badCfg)
#eval (guarded leakCfg)
#eval (!balanced leakCfg)

-- kind-coded locks: two independent kinds, balanced on all arms
def kCfg : Cfg :=
  { n := 4, entry := 0, edges := [(0, 1), (0, 2), (1, 3), (2, 3)],
    actions := [(0, "acq:spinlock"), (1, "acq:rcu"), (1, "rel:rcu"),
                (2, "rel:spinlock"), (3, "ret")] }
def kLeak : Cfg :=
  { n := 2, entry := 0, edges := [(0, 1)],
    actions := [(0, "acq:spinlock"), (1, "rel:spinlock"), (1, "rel:rcu"), (1, "ret")] }
#eval (balancedK kCfg, balancedK kLeak)
