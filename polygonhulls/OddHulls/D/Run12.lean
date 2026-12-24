module

public import OddHulls.D.Search

/-! The searches, `n ≤ 12`, in the kernel. -/

@[expose] public section

set_option autoImplicit false
namespace OddHulls.D.Search

theorem near4 : run false 4 = true := by decide +kernel
theorem far4 : run true 4 = true := by decide +kernel
theorem near5 : run false 5 = true := by decide +kernel
theorem far5 : run true 5 = true := by decide +kernel
theorem near6 : run false 6 = true := by decide +kernel
theorem far6 : run true 6 = true := by decide +kernel
theorem near7 : run false 7 = true := by decide +kernel
theorem far7 : run true 7 = true := by decide +kernel
theorem near8 : run false 8 = true := by decide +kernel
theorem far8 : run true 8 = true := by decide +kernel
theorem near9 : run false 9 = true := by decide +kernel
theorem far9 : run true 9 = true := by decide +kernel
theorem near10 : run false 10 = true := by decide +kernel
theorem far10 : run true 10 = true := by decide +kernel
theorem near11 : run false 11 = true := by decide +kernel
theorem far11 : run true 11 = true := by decide +kernel
theorem near12 : run false 12 = true := by decide +kernel
theorem far12 : run true 12 = true := by decide +kernel

/-! A false bound is rejected: for five cells `T = (18, 4)` is reached, so `(17, 4)` is too small. -/
example : visit true (L 17 4) 2 far far farTodo (farTodo ++ far) = false := by decide +kernel
example : visit true (L 18 4) 2 far far farTodo (farTodo ++ far) = true := by decide +kernel

end OddHulls.D.Search
