module

public import FixedProof.Last.Tails

@[expose] public section

namespace Last

/-- The transition scale at a sufficiently good cut is small both
relative to the square-root width and in units of the density drift.
The cut-quality bound is uniform over widths and families. -/
theorem transition_ratio_and_drift {r : ℕ} (hr : 3 ≤ r) {κ δ₀ : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (δ0 : 0 < δ₀) :
    ∃ η₀ > 0, ∀ {n m t u d K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ η₀ →
      (transition r m d K F δ₀ : ℝ) / √(m : ℝ) ≤ κ ∧
      h * (transition r m d K F δ₀ : ℝ) ≤ κ := by
  obtain ⟨η₀, η0, H⟩ := Cut.trans_spec hr δ0 hκ hκ1
  refine ⟨η₀, η0, ?_⟩
  intro n m t u d K h η F c hη
  obtain ⟨_, _, bound, _⟩ := H c hη
  unfold HH at bound
  have H0 := mul_nonneg (Nat.cast_nonneg (transition r m d K F δ₀)) c.hh.le
  have W0 := mul_nonneg (Nat.cast_nonneg (transition r m d K F δ₀))
    (one_div_nonneg.mpr (Real.sqrt_nonneg (m : ℝ)))
  rw [mul_add] at bound
  constructor
  · rw [div_eq_mul_one_div]
    linarith only [bound, H0]
  · rw [mul_comm]
    linarith only [bound, W0]

end Last
