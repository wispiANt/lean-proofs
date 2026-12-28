module

public import FixedProof.RangeThreeLocation
public import FixedProof.MainRanges
public import FixedProof.Proposition64Complete

@[expose] public section

namespace Last

/-- Module 20 from Proposition 64 and the initial cut of Theorem 56. -/
theorem range_three_of_curved_comparison {r a : ℕ} {C₁ : ℝ} (hr : 3 ≤ r)
    (curved : RangeThreeCurvedComparison r (1 / (16 * (a + 4))))
    (signs : RangeThreeSignTest r (1 / (16 * (a + 4)))) : RangeThreeBlocks r a C₁ :=
  range_three_of_location_step hr (range_three_step_of_curved_comparison hr curved signs)

/-- The strict-region theorem from the three ranges. -/
theorem main_of_curved_comparison {r : ℕ} (hr : 3 ≤ r)
    (curved : ∀ a : ℕ, RangeThreeCurvedComparison r (1 / (16 * (a + 4))))
    (signs : ∀ a : ℕ, RangeThreeSignTest r (1 / (16 * (a + 4))))
    (C₁ : ℝ) (hC₁ : 0 < C₁) : MainTheorem r C₁ :=
  main_of_range_three hr (fun a _ _ => range_three_of_curved_comparison hr (curved a) (signs a)) C₁ hC₁

end Last
