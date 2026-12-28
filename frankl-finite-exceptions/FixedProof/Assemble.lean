module

public import FixedProof.MainRanges
public import FixedProof.ThirdRange
public import FixedProof.Join

@[expose] public section

namespace FranklLarge

/-- The fixed-r theorem from the remaining range-(III) block conclusion.
The corner theorem chooses its constant before the strict-region result is used. -/
theorem frankl_fixed_of_range_three {r : ℕ} (hr : 3 ≤ r)
    (third : ∀ (a : ℕ) (C₁ : ℝ), 0 < C₁ → Last.RangeThreeBlocks r a C₁) :
    ∃ T : ℝ, ∀ t n k : ℕ, T ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  refine join_corner hr fun C₁ hC₁ => ?_
  obtain ⟨T, H⟩ := Last.main_of_range_three hr third C₁ hC₁
  refine ⟨max (T : ℝ) 1, fun t n k ht htk hk hl => ?_⟩
  have hT : T ≤ t := by exact_mod_cast (le_max_left (T : ℝ) 1).trans ht
  have ht1 : 1 ≤ t := by exact_mod_cast (le_max_right (T : ℝ) 1).trans ht
  apply H n k t hT ht1 htk hk
  convert hl using 2 <;> ring

end FranklLarge
