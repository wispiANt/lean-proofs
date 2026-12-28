module

public import Joined.TrialSuccessTail

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_common_profile (S A : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) :
    let q (i : ℤ) : ℝ := if i = 0 then 1 else min 1 (A*S^4/(i.natAbs : ℝ)^4)
    ∀ i : ℤ, (0 ≤ q i ∧ q i ≤ 1) ∧
      q i ^ 4 * (i.natAbs : ℝ)^16 ≤ A^4*S^16 ∧
      ∀ p : ℝ, p ≤ 1 → p * (i.natAbs : ℝ)^16 ≤ A^4*S^16 → p ≤ q i ^ 4 := by
  have hA0 : 0 ≤ A := by linarith
  dsimp only
  intro i
  by_cases hi : i = 0
  · subst i
    simp
    exact ⟨by positivity, fun _ h _ => h⟩
  have hn : 0 < (i.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hi
  let u := A*S^4/(i.natAbs : ℝ)^4
  have he : u^4 * (i.natAbs : ℝ)^16 = A^4*S^16 := by
    unfold u
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
    exact div_mul_cancel₀ _ (by positivity)
  simp only [ite_eq_right hi]
  refine ⟨⟨le_min zero_le_one (by positivity), min_le_left _ _⟩, ?_, ?_⟩
  · rw [← he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (min_le_right 1 u) 4) (by positivity)
  · intro p hp ht
    rw [← he] at ht
    rcases le_total 1 u with h|h
    · rw [min_eq_left h, one_pow]
      exact hp
    · rw [min_eq_right h]
      exact le_of_mul_le_mul_right ht (by positivity)

end Window.Pairs
