module

public import FixedProof.CornerSolution

@[expose] public section

namespace FranklLarge

theorem join_corner {r : ℕ} (hr : 3 ≤ r)
    (small : ∀ C₁ : ℝ, 0 < C₁ →
    ∃ T : ℝ, ∀ t n k : ℕ, T ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      t * (r * ((n : ℝ) - k) - n + 2 * t) < C₁ * n * Real.log t →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F)) :
    ∃ T : ℝ, ∀ t n k : ℕ, T ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  obtain ⟨C, corner⟩ := corner_one_family_full hr
  let D := max C 1
  obtain ⟨T, last⟩ := small D (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨max C (max T 1), ?_⟩
  intro t n k ht htk hk
  obtain ⟨hc, ht'⟩ := max_le_iff.mp ht
  obtain ⟨hT, h1⟩ := max_le_iff.mp ht'
  rcases lt_or_ge (t * (r * ((n : ℝ) - k) - n + 2 * t)) (D * n * Real.log t) with hl | hl
  · exact last t n k hT htk hk hl
  · apply corner t n k hc htk hk
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg n))
      (Real.log_nonneg h1)) hl

end FranklLarge
