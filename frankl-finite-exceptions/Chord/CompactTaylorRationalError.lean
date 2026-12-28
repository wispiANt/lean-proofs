module

public import Chord.CompactMomentTaylor

@[expose] public section

/-! Rational errors for centered approximations on compact rectangles,
including the error in each rational center coefficient. -/

open Set

namespace Chord

noncomputable def rationalCenteredSeries (n : ℕ) (c : ℕ → ℚ) (z₀ z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), ((z₀-z)^j/j.factorial)*(c j : ℝ)

theorem dampedMoment_rationalTaylor_error (k n : ℕ) (c e : ℕ → ℚ) {z₀ z ρ : ℝ}
    (hz₀ : 0 ≤ z₀) (hz : 0 ≤ z) (hρ : |z-z₀| ≤ ρ)
    (hcoeff : ∀ j ∈ Finset.range (n+1), |dampedMoment (k+j) z₀-(c j : ℝ)| ≤ (e j : ℝ)) :
    |dampedMoment k z-rationalCenteredSeries n c z₀ z| ≤
      ρ^(n+1)/((n+1).factorial*(k+n+2 : ℕ))+
        ∑ j ∈ Finset.range (n+1), (ρ^j/j.factorial)*(e j : ℝ) := by
  have hρ₀ := (abs_nonneg _).trans hρ
  let T := dampedMomentTaylor k n z₀ z
  have hT := dampedMomentTaylor_error k n hz₀ hz
  have hT' : |dampedMoment k z-T| ≤ ρ^(n+1)/((n+1).factorial*(k+n+2 : ℕ)) :=
    hT.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hρ _) (by positivity))
  apply (abs_sub_le _ T _).trans (add_le_add hT' ?_)
  unfold T dampedMomentTaylor rationalCenteredSeries
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_sub,abs_mul,abs_div,abs_pow,abs_of_nonneg (show (0 : ℝ) ≤ (j.factorial : ℝ) from Nat.cast_nonneg _),abs_sub_comm z₀ z]
  have he : 0 ≤ (e j : ℝ) := (abs_nonneg _).trans (hcoeff j hj)
  exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hρ _)
    (Nat.cast_nonneg _)) (hcoeff j hj) (abs_nonneg _) (div_nonneg (pow_nonneg hρ₀ _) (Nat.cast_nonneg _))

theorem exp_neg_rationalTaylor_error (n : ℕ) {z₀ z ρ : ℝ} {c ε : ℚ}
    (hz₀ : 0 ≤ z₀) (hz : 0 ≤ z) (hρ : |z-z₀| ≤ ρ)
    (hc : |Real.exp (-z₀)-(c : ℝ)| ≤ (ε : ℝ)) :
    |Real.exp (-z)-(c : ℝ)*expTaylor n (z₀-z)| ≤
      ρ^(n+1)/(n+1).factorial+(ε : ℝ)*(∑ j ∈ Finset.range (n+1), ρ^j/j.factorial) := by
  have hρ₀ := (abs_nonneg _).trans hρ
  have hT := exp_taylor_error_of_nonpos n (neg_nonpos.mpr hz₀) (neg_nonpos.mpr hz)
  rw [show -z-(-z₀) = z₀-z by ring,abs_sub_comm z₀ z] at hT
  let S := expTaylor n (z₀-z)
  have hS : |S| ≤ ∑ j ∈ Finset.range (n+1), ρ^j/j.factorial := by
    unfold S expTaylor
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ (j.factorial : ℝ) from Nat.cast_nonneg _),abs_pow,abs_sub_comm z₀ z]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hρ _)
      (Nat.cast_nonneg _)
  apply (abs_sub_le _ (Real.exp (-z₀)*S) _).trans
  apply add_le_add
  · exact hT.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hρ _) (by positivity))
  · rw [← sub_mul,abs_mul]
    exact mul_le_mul hc hS (abs_nonneg _) ((abs_nonneg _).trans hc)

end Chord
