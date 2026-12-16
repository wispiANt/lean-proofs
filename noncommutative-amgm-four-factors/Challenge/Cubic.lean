module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Cubic
noncomputable section

/-- Fraction of ordered triples with distinct indices. -/
def coeff (n : ℕ) : ℝ := ((n : ℝ) - 1) * (n - 2 : ℝ) / (n : ℝ)^2

end
end Cubic
