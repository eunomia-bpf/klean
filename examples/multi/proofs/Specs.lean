import VerifyBundle.Add.AddProg
import VerifyBundle.Hex.HexProg

/-!
Interface certificates for the unmodified multi-file example.  The extracted
modules (`VerifyBundle.*`) are generated fresh in an ephemeral work directory by
`klean verify`; nothing here is checked in except these hand-written contracts.
-/
namespace VerifyProof

theorem add_u32_arity : VerifyBundle.Add.AddSrc.fn_add_u32.fnParams.length = 2 := rfl
theorem add_one_arity : VerifyBundle.Add.AddSrc.fn_add_one.fnParams.length = 1 := rfl
theorem hex_nibble_arity : VerifyBundle.Hex.HexSrc.fn_hex_nibble.fnParams.length = 1 := rfl
theorem hex_plus_one_arity : VerifyBundle.Hex.HexSrc.fn_hex_plus_one.fnParams.length = 1 := rfl

end VerifyProof
