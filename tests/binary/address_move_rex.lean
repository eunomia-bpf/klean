import Solver.Binary.Decode

open Solver.Binary X86

-- Redundant REX.X (0x4a) and REX.R (0x4c) MOVABS encodings decode to the
-- same register-immediate write as their plain REX.W forms, so the
-- address-move proposer must accept the full REX.W range, not only
-- 0x48/0x49. Each check is kernel-decided against the exact bytes.
example : decode [0x48, 0xb8, 0x00, 0x10, 0x40, 0, 0, 0, 0, 0] = some (.user
    ⟨.mov .q (.reg .rax) (.imm 0x401000), 10⟩) := by decide +kernel
example : decode [0x4a, 0xb8, 0x00, 0x10, 0x40, 0, 0, 0, 0, 0] = some (.user
    ⟨.mov .q (.reg .rax) (.imm 0x401000), 10⟩) := by decide +kernel
example : decode [0x4c, 0xb8, 0x00, 0x10, 0x40, 0, 0, 0, 0, 0] = some (.user
    ⟨.mov .q (.reg .rax) (.imm 0x401000), 10⟩) := by decide +kernel
example : decode [0x4d, 0xb8, 0x00, 0x10, 0x40, 0, 0, 0, 0, 0] = some (.user
    ⟨.mov .q (.reg .r8) (.imm 0x401000), 10⟩) := by decide +kernel
example : decode [0x4b, 0xb8, 0x00, 0x10, 0x40, 0, 0, 0, 0, 0] = some (.user
    ⟨.mov .q (.reg .r8) (.imm 0x401000), 10⟩) := by decide +kernel
-- Sign-extending C7 form: redundant REX.X still targets r8 only via REX.B.
example : decode [0x49, 0xc7, 0xc0, 0x00, 0x10, 0x40, 0] = some (.user
    ⟨.mov .q (.reg .r8) (.imm 0x401000), 7⟩) := by decide +kernel
example : decode [0x4b, 0xc7, 0xc0, 0x00, 0x10, 0x40, 0] = some (.user
    ⟨.mov .q (.reg .r8) (.imm 0x401000), 7⟩) := by decide +kernel
-- Non-W REX (0x40) with a 64-bit immediate slice is rejected outright.
example : decode [0x40, 0xb8, 0x00, 0x10, 0x40, 0, 0, 0, 0, 0] = none := by decide +kernel
