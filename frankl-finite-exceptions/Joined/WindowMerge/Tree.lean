module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace WindowMerge

/-- A level-by-level recursion for the largest moment on a binary tree.
The factor can change at the top levels and the cap losses enter additively. -/
theorem tree_moment_recursion (moment factor loss bound : ℕ → ℝ)
    (base : moment 0 ≤ bound 0)
    (factor_nonneg : ∀ k, 0 ≤ factor k)
    (step : ∀ k, moment (k+1) ≤ factor k * (moment k + moment k) + loss k)
    (bound_step : ∀ k, factor k * (bound k + bound k) + loss k ≤ bound (k+1)) :
    ∀ k, moment k ≤ bound k := by
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    exact (step k).trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left (add_le_add ih ih) (factor_nonneg k)) _).trans (bound_step k))

/-- For the factor 1.5 in §14.3 and a uniformly bounded cap loss, subtracting
the resulting geometric series gives an explicit envelope of order `3^k`. -/
theorem tree_moment_balanced (moment : ℕ → ℝ) (base loss : ℝ)
    (hbase : moment 0 ≤ base)
    (hstep : ∀ k, moment (k+1) ≤ (3/2) * (moment k + moment k) + loss) :
    ∀ k, moment k ≤ (base + loss/2) * 3^k - loss/2 := by
  apply tree_moment_recursion moment (fun _ => 3/2) (fun _ => loss)
  · simpa using hbase
  · intro; norm_num
  · exact hstep
  · intro k
    rw [pow_succ]
    ring_nf
    exact le_rfl


/-- A dyadic level grows more slowly than the paper's exponent `1.6`. -/
theorem dyadic_moment_growth (k : ℕ) : (3 : ℝ)^k ≤ ((2 : ℝ)^k) ^ (8/5 : ℝ) := by
  have hthree : (3 : ℝ) ≤ (2 : ℝ) ^ (8/5 : ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 3)
      (by positivity : 0 ≤ (2 : ℝ) ^ (8/5 : ℝ)) (by norm_num : (0 : ℝ) < 5)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (8/5 : ℝ)*5 = 8 by norm_num, Real.rpow_natCast]
  calc
    _ ≤ ((2 : ℝ) ^ (8/5 : ℝ))^k := pow_le_pow_left₀ (by norm_num) hthree k
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (8/5 : ℝ)]

/-- Sum of the mean error per leaf once the geometric decay per level is
known. This bound is valid at every depth and for arbitrary finite clips. -/
theorem tree_mean_error (error : ℕ → ℝ) (scale ratio : ℝ)
    (hs : 0 ≤ scale) (hr : 0 ≤ ratio) (hr1 : ratio < 1)
    (herror : ∀ k, error k ≤ scale * ratio^k) (depth : ℕ) :
    (∑ k ∈ Finset.range depth, error k) ≤ scale / (1-ratio) := by
  have hden : 0 < 1-ratio := by linarith
  have hpref (n : ℕ) :
      (∑ k ∈ Finset.range n, error k) ≤ scale / (1-ratio) * (1-ratio^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hs' : scale / (1-ratio) * (1-ratio) = scale :=
        div_mul_cancel₀ _ hden.ne'
      exact (add_le_add ih (herror n)).trans_eq (by
        linear_combination -(ratio^n) * hs')
  exact (hpref depth).trans (by
    simpa using mul_le_mul_of_nonneg_left
      (sub_le_self (1 : ℝ) (pow_nonneg hr depth)) (div_nonneg hs hden.le))

end WindowMerge
