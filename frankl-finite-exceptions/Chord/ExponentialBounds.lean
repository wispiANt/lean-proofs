module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set

namespace Chord

noncomputable def expTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), x ^ j / j.factorial

/-- The Lagrange remainder for the exponential on a nonpositive interval,
with arbitrary center in that interval. -/
theorem exp_taylor_error_of_nonpos (n : ℕ) {x₀ x : ℝ} (h₀ : x₀ ≤ 0) (hx : x ≤ 0) :
    |Real.exp x - Real.exp x₀ * expTaylor n (x - x₀)| ≤
      |x - x₀| ^ (n + 1) / (n + 1).factorial := by
  by_cases he : x₀ = x
  · subst x
    simp [expTaylor, Finset.sum_range_succ', zero_pow, Nat.factorial_succ]
  have hdiff : ContDiff ℝ (n + 1 : ℕ) Real.exp := Real.contDiff_exp
  obtain ⟨ξ, hξ, ht⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := n) he hdiff.contDiffOn
  have hderiv (j : ℕ) (y : ℝ) : iteratedDeriv j Real.exp y = Real.exp y := by
    simpa using congrFun (iteratedDeriv_exp_const_mul j 1) y
  have hpoly : taylorWithinEval Real.exp n (uIcc x₀ x) x₀ x =
      Real.exp x₀ * expTaylor n (x - x₀) := by
    rw [taylor_within_apply, expTaylor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      Real.contDiff_exp.contDiffAt left_mem_uIcc, hderiv]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  have hξle : ξ ≤ 0 := hξ.2.le.trans (max_le h₀ hx)
  rw [hpoly, hderiv] at ht
  rw [ht, abs_div, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1).factorial)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ 1 * |x - x₀| ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hξle) (pow_nonneg (abs_nonneg _) _)
    _ = _ := one_mul _

theorem exp_neg_taylor_error (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    |Real.exp (-a) - expTaylor n (-a)| ≤ a ^ (n + 1) / (n + 1).factorial := by
  simpa [abs_of_nonneg ha] using exp_taylor_error_of_nonpos n le_rfl (neg_nonpos.mpr ha)

end Chord
