module

public import Chord.IntegralBounds
public import Chord.RationalError

@[expose] public section

/-! Taylor approximants about rational centers for the entire
integral functions used in the degree-eight boxes. -/

open MeasureTheory Set

namespace Chord

noncomputable def dampedMoment (k : ℕ) (z : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, u^k*Real.exp (-z*u)

noncomputable def dampedMomentTaylor (k n : ℕ) (z₀ z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), ((z₀-z)^j/j.factorial)*dampedMoment (k+j) z₀

theorem dampedMomentTaylor_integral (k n : ℕ) (z₀ z : ℝ) :
    dampedMomentTaylor k n z₀ z =
      ∫ u in (0 : ℝ)..1, u^k*Real.exp (-z₀*u)*expTaylor n ((z₀-z)*u) := by
  unfold dampedMomentTaylor expTaylor
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [dampedMoment,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [mul_pow,pow_add]
    ring
  · intro j _
    exact (by fun_prop : Continuous (fun u : ℝ =>
      u^k*Real.exp (-z₀*u)*(((z₀-z)*u)^j/j.factorial))).intervalIntegrable _ _

theorem dampedMomentTaylor_error (k n : ℕ) {z₀ z : ℝ} (hz₀ : 0 ≤ z₀) (hz : 0 ≤ z) :
    |dampedMoment k z-dampedMomentTaylor k n z₀ z| ≤
      |z-z₀|^(n+1)/((n+1).factorial*(k+n+2 : ℕ)) := by
  rw [dampedMoment,dampedMomentTaylor_integral]
  let F (u : ℝ) := u^k*Real.exp (-z*u)-u^k*Real.exp (-z₀*u)*expTaylor n ((z₀-z)*u)
  have h₁ : Continuous (fun u : ℝ => u^k*Real.exp (-z*u)) := by fun_prop
  have h₂ : Continuous (fun u : ℝ => u^k*Real.exp (-z₀*u)*expTaylor n ((z₀-z)*u)) := by
    unfold expTaylor
    fun_prop
  have hF : Continuous F := h₁.sub h₂
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  change |∫ u in 0..1, F u| ≤ _
  rw [← Real.norm_eq_abs]
  let R := |z-z₀|^(n+1)/((n+1).factorial : ℝ)
  have hR : (∫ u in (0 : ℝ)..1, R*u^(k+n+1)) = R/(k+n+2 : ℕ) := by
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp [Nat.cast_add]
    ring
  rw [← div_div, ← hR]
  apply (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
  apply intervalIntegral.integral_mono_on zero_le_one (hF.norm.intervalIntegrable _ _)
    ((continuous_id.pow _).const_mul R |>.intervalIntegrable _ _)
  intro u hu
  have h := exp_taylor_error_of_nonpos n
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz₀) hu.1)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hu.1)
  have he : -z*u-(-z₀*u) = (z₀-z)*u := by ring
  rw [he,abs_mul,abs_sub_comm z₀ z,abs_of_nonneg hu.1,mul_pow] at h
  rw [Real.norm_eq_abs]
  change |F u| ≤ R*u^(k+n+1)
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg hu.1 k)
  change u^k*|Real.exp (-z*u)-Real.exp (-z₀*u)*expTaylor n ((z₀-z)*u)| ≤ _ at h'
  dsimp only [F,R]
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hu.1 k),show k+n+1 = k+(n+1) by omega,pow_add]
  convert h' using 1
  simp only [div_eq_mul_inv]
  ring

end Chord
