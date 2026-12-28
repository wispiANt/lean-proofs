module

public import Mathlib.Tactic

@[expose] public section

namespace WindowRanks

/-- The squared degree factors from §2.4 have bases bounded away
from one under a margin proportional to the observed part size. -/
theorem hidden_field_spectral_margin (m k s c : ℝ)
    (hk : 0 < k) (hc : 0 < c) (hs : 0 ≤ s) :
    (c*k ≤ s-k → k/s ≤ 1/(1+c)) ∧
    (c*k ≤ m-k-s → (k/(m-s))*(s/(m-k)) ≤ 1/(1+c)) := by
  have h₁ : 0 < 1+c := by positivity
  constructor
  · intro h
    have hs' : 0 < s := by nlinarith
    apply (div_le_div_iff₀ hs' h₁).mpr
    nlinarith only [h]
  · intro h
    have hmk : 0 < m-k := by nlinarith [mul_pos hc hk]
    have hms : 0 < m-s := by nlinarith [mul_pos hc hk]
    have B : s / (m-k) ≤ 1 := (div_le_one hmk).mpr (by nlinarith [mul_pos hc hk])
    have A : k / (m-s) ≤ 1 / (1+c) := by
      apply (div_le_div_iff₀ hms h₁).mpr
      nlinarith only [h]
    simpa only [mul_one] using mul_le_mul A B (div_nonneg hs hmk.le) (by positivity)

end WindowRanks
