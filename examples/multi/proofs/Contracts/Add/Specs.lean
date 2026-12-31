import VerifyBundle.Add.AddProg

namespace VerifyProof

theorem add_u32_arity : VerifyBundle.Add.AddSrc.fn_add_u32.fnParams.length = 2 := rfl
theorem add_one_arity : VerifyBundle.Add.AddSrc.fn_add_one.fnParams.length = 1 := rfl

end VerifyProof
