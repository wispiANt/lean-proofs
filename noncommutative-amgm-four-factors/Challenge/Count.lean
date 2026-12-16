module

public import Challenge.Constants

@[expose] public section

/-! The count of ordered quadruples, in its own module (see `Challenge.lean`). -/

namespace Recht
noncomputable section

/-- The number `n(n-1)(n-2)(n-3)` of ordered quadruples of distinct indices. -/
def count (n : ℕ) : ℝ := (n:ℝ)*(n-1 : ℝ)*(n-2 : ℝ)*(n-3 : ℝ)

end
end Recht
