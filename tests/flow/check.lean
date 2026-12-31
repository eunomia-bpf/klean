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
