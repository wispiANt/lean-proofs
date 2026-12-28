module

public import FixedProof.RangeThreeLocation
public import FixedProof.Assemble

@[expose] public section

namespace FranklLarge

/-- The final assembly with the range-(III) Step assertion as the remaining input. -/
theorem frankl_fixed_of_range_three_step {r : ℕ} (hr : 3 ≤ r)
    (third : ∀ (a : ℕ) (C₁ : ℝ), 0 < C₁ → Last.RangeThreeStep r a C₁) :
    ∃ T : ℝ, ∀ t n k : ℕ, T ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) :=
  frankl_fixed_of_range_three hr fun a C₁ hC₁ =>
    Last.range_three_of_location_step hr (third a C₁ hC₁)

end FranklLarge
