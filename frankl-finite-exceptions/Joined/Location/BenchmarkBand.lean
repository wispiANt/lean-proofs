module

public import Joined.Location.BenchmarkSummation

@[expose] public section

namespace Location

private theorem benchmark_gaussian_derivative (t : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y^2/2)) (-t * Real.exp (-t^2/2)) t := by
  have h := (((hasDerivAt_pow 2 t).neg).div_const 2).exp
  convert h using 1
  norm_num
  ring

private theorem benchmark_first_derivative (κ t : ℝ) :
    HasDerivAt (benchmarkIntegrand κ)
      ((-t + κ * (-t^4 + 6*t^2 - 3)) * Real.exp (-t^2/2)) t := by
  have hp : HasDerivAt (fun y : ℝ => y^3 - 3*y) (3*t^2 - 3) t := by
    convert (hasDerivAt_pow 3 t).sub ((hasDerivAt_id t).const_mul 3) using 1 <;> first | (funext y; rfl) | simp
  have h := (hp.const_mul κ).const_add 1 |>.mul (benchmark_gaussian_derivative t)
  convert h using 1
  · funext y; simp [benchmarkIntegrand]
  · simp
    ring

private theorem benchmark_integrand_iteratedDeriv (κ t : ℝ) :
    iteratedDeriv 2 (benchmarkIntegrand κ) t =
      (t^2 - 1 + κ * (t^5 - 10*t^3 + 15*t)) * Real.exp (-t^2/2) := by
  have hd : deriv (benchmarkIntegrand κ) =
      (fun y => (-y + κ * (-y^4 + 6*y^2 - 3)) * Real.exp (-y^2/2)) :=
    funext fun y => (benchmark_first_derivative κ y).deriv
  rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ', iteratedDeriv_one, hd]
  apply HasDerivAt.deriv
  have hp : HasDerivAt (fun y : ℝ => -y^4 + 6*y^2 - 3) (-4*t^3 + 12*t) t := by
    convert (((hasDerivAt_pow 4 t).neg).add ((hasDerivAt_pow 2 t).const_mul 6)).sub_const 3 using 1
    ring
  have h := ((hasDerivAt_id t).neg.add (hp.const_mul κ)).mul (benchmark_gaussian_derivative t)
  convert h using 1
  · funext y; simp
  · simp
    ring

/-- A polynomial derivative bound on a Gaussian quadrature band. -/
theorem benchmark_integrand_second_deriv_le (κ t R : ℝ) (hR : |t| ≤ R) :
    |iteratedDeriv 2 (benchmarkIntegrand κ) t| ≤
      R^2 + 1 + |κ| * (R^5 + 10*R^3 + 15*R) := by
  have hR₀ : 0 ≤ R := (abs_nonneg t).trans hR
  have hexp : Real.exp (-t^2/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg t])
  have hs (n : ℕ) : |t|^n ≤ R^n := pow_le_pow_left₀ (abs_nonneg _) hR _
  have hp : |t^2 - 1| ≤ R^2 + 1 := by
    apply (show |t^2 - 1| ≤ |t^2| + |(1 : ℝ)| by simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (t^2) (-1)).trans
    simpa [abs_of_nonneg (sq_nonneg t), sq_abs] using add_le_add_right (hs 2) (1 : ℝ)
  have hq : |t^5 - 10*t^3 + 15*t| ≤ R^5 + 10*R^3 + 15*R := by
    have h₁ := abs_add_le (t^5 - 10*t^3) (15*t)
    have h₂ : |t^5 - 10*t^3| ≤ |t^5| + |10*t^3| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (t^5) (-(10*t^3))
    rw [abs_pow, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (10 : ℝ)), abs_pow] at h₂
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (15 : ℝ))] at h₁
    nlinarith only [h₁, h₂, hs 5, hs 3, hR]
  rw [benchmark_integrand_iteratedDeriv, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_of_le_one_right (abs_nonneg _) hexp).trans
  exact (abs_add_le _ _).trans (add_le_add hp
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq (abs_nonneg κ)))

end Location
