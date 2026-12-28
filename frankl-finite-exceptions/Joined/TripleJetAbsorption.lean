module

public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_jet_absorption (B s t r : ℝ) (hs : 0 ≤ s) (hsB : s ≤ B)
    (hr : 0 ≤ r) (ht : t^2 ≤ 2*B*r) :
    let K := (1+3*B)*(1+8*B^2)
    |t| * Real.exp (-r) ≤ K ∧ |t^2-s| * Real.exp (-r) ≤ K ∧
      |t^3-3*s*t| * Real.exp (-r) ≤ K := by
  intro K
  have hB := hs.trans hsB
  have h₁ (j : ℕ) (hj : j ≤ 4) : |t^j| ≤ 1+t^4 := by
    rw [abs_pow]
    rcases le_total |t| 1 with h|h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · have he := pow_le_pow_right₀ h hj
      rw [(show Even (4:ℕ) from ⟨2,rfl⟩).pow_abs] at he
      exact he.trans (le_add_of_nonneg_left zero_le_one)
  have ht₁ : |t| ≤ 1+t^4 := by simpa using h₁ 1 (by decide)
  have hscale : (1+t^4)*Real.exp (-r) ≤ 1+8*B^2 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have h₂ := Real.pow_div_factorial_le_exp r hr 2
    norm_num at h₂
    have h₃ := pow_le_pow_left₀ (sq_nonneg _) ht 2
    nlinarith only [Real.one_le_exp_iff.mpr hr,h₃,
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 8*B^2)]
  have hbound (z : ℝ) (hz : |z| ≤ (1+3*B)*(1+t^4)) : |z| *Real.exp (-r) ≤ K := by
    unfold K
    exact (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hscale (by positivity)))
  refine ⟨hbound t ?_,hbound _ ?_,hbound _ ?_⟩
  · exact ht₁.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  · refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hs]
    nlinarith [h₁ 2 (by decide),mul_nonneg hB (by positivity : 0 ≤ t^4)]
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*s)]
    rw [add_mul,one_mul]
    exact add_le_add (h₁ 3 (by decide)) (mul_le_mul (by linarith) ht₁ (abs_nonneg _) (by positivity))

end Window.Pairs
