module

public import Chord.CenteredMomentTaylor

@[expose] public section

/-! Scaling the entire functions to [0,1], and computing the rational
center coefficients with a certified exponential Taylor error. -/

open Set MeasureTheory

namespace Chord

theorem psi_eq_dampedMoment (a m : ℝ) : psi a m = a*dampedMoment 0 (m*a) := by
  unfold psi dampedMoment
  have h := intervalIntegral.smul_integral_comp_mul_left (fun r : ℝ => Real.exp (-m*r))
    (a := (0 : ℝ)) (b := (1 : ℝ)) a
  simpa only [mul_zero,mul_one,smul_eq_mul,pow_zero,one_mul,neg_mul,mul_assoc] using h.symm

theorem psi₂_eq_dampedMoments (a m : ℝ) :
    psi₂ a m = a^2*(dampedMoment 0 (m*a)-dampedMoment 1 (m*a)) := by
  unfold psi₂ dampedMoment
  simp only [pow_zero,one_mul,pow_one]
  have h₁ : Continuous (fun r : ℝ => Real.exp (-(m*a)*r)) := by fun_prop
  have h₂ : Continuous (fun r : ℝ => r*Real.exp (-(m*a)*r)) := by fun_prop
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_mul_left (fun r : ℝ => (a-r)*Real.exp (-m*r))
    (a := (0 : ℝ)) (b := (1 : ℝ)) a
  simp only [mul_zero,mul_one,smul_eq_mul] at h
  rw [← h,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [show -m*(a*r) = -(m*a)*r by ring]
  ring

noncomputable def centerMomentCoefficient (k n : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), ((-z)^j/j.factorial)/(k+j+1 : ℕ)

theorem centerMomentCoefficient_error (k n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    |dampedMoment k z-centerMomentCoefficient k n z| ≤
      z^(n+1)/((n+1).factorial*(k+n+2 : ℕ)) := by
  simpa only [dampedMomentTaylor,centerMomentCoefficient,sub_zero,zero_sub,
    abs_of_nonneg hz,show ∀ j : ℕ, dampedMoment j 0 = 1/(j+1 : ℕ) from by
      intro j
      simp [dampedMoment,integral_pow,Nat.cast_succ],
    div_eq_mul_inv,one_mul] using
    dampedMomentTaylor_error k n (z₀ := 0) (z := z) le_rfl hz

end Chord
