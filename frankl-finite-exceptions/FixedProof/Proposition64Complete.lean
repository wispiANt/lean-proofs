module

public import FixedProof.Proposition64Nonvanishing
public import FixedProof.RangeThreeSlackErrors

@[expose] public section

namespace Last

/-- The vanishing-scale case of Proposition 64 from the zero-tilt
comparison and the assigned prescribed-label sign test. -/
theorem range_three_vanishing_of_curved_comparison {r : ℕ} (hr : 3 ≤ r) {ξ : ℝ}
    (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (curved : RangeThreeCurvedComparison r ξ)
    (signs : RangeThreeSignTest r ξ) : RangeThreeVanishingStep r ξ := by
  have central := range_three_central_slack_from_bounds hr hξ0 hξ1 curved (range_three_slack_errors hr hξ0 hξ1)
  exact range_three_vanishing_of_rounding hr hξ0 hξ1
    (range_three_integrality_of_slack hr hξ0 hξ1 central) signs


theorem range_three_step_of_curved_comparison {r a : ℕ} {C₁ : ℝ} (hr : 3 ≤ r)
    (curved : RangeThreeCurvedComparison r (1 / (16 * (a + 4))))
    (signs : RangeThreeSignTest r (1 / (16 * (a + 4)))) : RangeThreeStep r a C₁ := by
  let ξ : ℝ := 1 / (16 * (a + 4))
  have ξ0 : 0 < ξ := by unfold ξ; positivity
  have ξ1 : ξ ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith only [(Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ))])
  exact range_three_step_of_cases hr (range_three_nonvanishing_of_curved_comparison hr ξ0 ξ1 curved)
    (range_three_vanishing_of_curved_comparison hr ξ0 ξ1 curved signs)

end Last
