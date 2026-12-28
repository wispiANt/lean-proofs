module

public import Chord.ExponentialBounds

@[expose] public section

/-! Lagrange remainder with a rational upper bound on the exponential
throughout the interval of expansion. -/

open Set

namespace Chord

theorem exp_taylor_error_bounded (n : ℕ) {x₀ x C : ℝ}
    (hC : Real.exp (max x₀ x) ≤ C) :
    |Real.exp x - Real.exp x₀ * expTaylor n (x-x₀)| ≤
      C*(|x-x₀|^(n+1)/(n+1).factorial) := by
  by_cases he : x₀ = x
  · subst x₀
    simp [expTaylor,Finset.sum_range_succ',zero_pow,Nat.factorial_succ]
  have hd : ContDiff ℝ (n+1 : ℕ) Real.exp := Real.contDiff_exp
  obtain ⟨ξ,hξ,ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) he hd.contDiffOn
  have hd' (j : ℕ) (y : ℝ) : iteratedDeriv j Real.exp y = Real.exp y := by
    simpa using congrFun (iteratedDeriv_exp_const_mul j 1) y
  have hpoly : taylorWithinEval Real.exp n (uIcc x₀ x) x₀ x =
      Real.exp x₀*expTaylor n (x-x₀) := by
    rw [taylor_within_apply,expTaylor,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      Real.contDiff_exp.contDiffAt left_mem_uIcc,hd']
    simp only [smul_eq_mul,div_eq_mul_inv]
    ring
  rw [hpoly,hd'] at ht
  rw [ht,abs_div,abs_mul,abs_of_nonneg (Real.exp_pos _).le,abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n+1).factorial),mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hξ.2.le).trans hC) (by positivity)

theorem expTaylor_three_error_on_unit {s : ℝ} (hs : |s| ≤ 1) :
    |Real.exp s-(1+s+s^2/2+s^3/6)| ≤ Real.exp 1*|s|^4/24 := by
  have h := exp_taylor_error_bounded 3 (x₀ := 0) (x := s)
    (Real.exp_le_exp.mpr (max_le (zero_le_one' ℝ) ((le_abs_self s).trans hs)))
  have he : expTaylor 3 s = 1+s+s^2/2+s^3/6 := by
    norm_num [expTaylor,Finset.sum_range_succ,Nat.factorial]
  simpa only [sub_zero,Real.exp_zero,one_mul,he,show (4 : ℕ).factorial = 24 by decide,
    Nat.cast_ofNat,mul_div_assoc] using h

end Chord
