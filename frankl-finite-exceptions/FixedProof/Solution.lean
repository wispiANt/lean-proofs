module

public import FixedProof.Proposition64Final
public import FixedProof.RangeThreeCurved
public import FixedProof.RangeThreeSign
public import FixedProof.PrescribedAtCut
public import FixedProof.Lemma62Exceptions
public import FixedProof.Lemma62Residual

@[expose] public section

namespace FranklLarge

theorem frankl_fixed {r : ℕ} (hr : 3 ≤ r) :
    ∃ T : ℝ, ∀ t n k : ℕ, T ≤ t → t ≤ k → r * k ≤ (r - 1) * n →
      (∃ F : Finset (Finset (Fin n)), Admissible r t k F ∧ F.card = best r t k n) ∧
      ∀ F : Finset (Finset (Fin n)), Admissible r t k F →
        F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBestFrankl r t k F) := by
  have exponents (a : ℕ) : 0 < (1 / (16 * (a + 4)) : ℝ) ∧ (1 / (16 * (a + 4)) : ℝ) ≤ 1 := by
    have h : (1 : ℝ) ≤ 16 * ((a : ℝ) + 4) := by
      have := Nat.cast_nonneg (α := ℝ) a
      linarith
    have hp := zero_lt_one.trans_le h
    exact ⟨one_div_pos.mpr hp, (div_le_one hp).mpr h⟩
  apply frankl_fixed_of_curved_comparison hr
  · intro a
    obtain ⟨ξ0, ξ1⟩ := exponents a
    exact Last.range_three_curved_comparison hr ξ0 ξ1
      (Last.range_three_lemma62a hr ξ0 ξ1) (Last.range_three_lemma62d hr ξ0 ξ1)
  · intro a
    obtain ⟨ξ0, ξ1⟩ := exponents a
    exact Last.range_three_sign_test hr ξ0 ξ1
      (Last.Signs.range_three_prescribed_at_cut hr ξ0 ξ1
        (Last.range_three_lemma62a hr ξ0 ξ1) (Last.range_three_lemma62d hr ξ0 ξ1))

end FranklLarge
