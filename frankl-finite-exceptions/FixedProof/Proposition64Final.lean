module

public import FixedProof.LocationAssembly
public import FixedProof.Proposition64Strict

@[expose] public section

namespace FranklLarge

/-- The fixed-r theorem, conditional on Proposition 63 and the
prescribed-label sign test. The corner fixes its constant before the
strict-region threshold is selected. -/
theorem frankl_fixed_of_curved_comparison {r : ℕ} (hr : 3 ≤ r)
    (curved : ∀ a : ℕ, Last.RangeThreeCurvedComparison r (1 / (16 * (a + 4))))
    (signs : ∀ a : ℕ, Last.RangeThreeSignTest r (1 / (16 * (a + 4)))) :
    ∃ T : ℝ, ∀ t n k : ℕ, T ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) :=
  frankl_fixed_of_range_three_step hr fun a _ _ =>
    Last.range_three_step_of_curved_comparison hr (curved a) (signs a)

end FranklLarge
