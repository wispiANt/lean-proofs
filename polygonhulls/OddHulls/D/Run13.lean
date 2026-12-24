module

public import OddHulls.D.Search

/-! The searches, `n = 13`, and `near` for `n = 14`, in the kernel. -/

@[expose] public section

set_option autoImplicit false
namespace OddHulls.D.Search

theorem near13 : run false 13 = true := by decide +kernel
theorem far13 : run true 13 = true := by decide +kernel
theorem near14 : run false 14 = true := by decide +kernel

end OddHulls.D.Search
