module
public import Krivine.MixTailNum

@[expose] public section

noncomputable section
namespace Krivine.Mix
open Finset PowerSeries

def odd (c : PowerSeries ℝ) (n : ℕ) := term c (Real.arsinh 1) (2*n)

def baseline (n : ℕ) := (Real.arsinh 1)^(2*n+1) / ((2*n+1).factorial:ℝ)

lemma odd_nonneg (c : PowerSeries ℝ) (n : ℕ) : 0 ≤ odd c n :=
  mul_nonneg (abs_nonneg _) (pow_nonneg R_nonneg _)

lemma weighted_bound {c : PowerSeries ℝ} {n : ℕ} {a : ℝ}
    (ha : 0 ≤ a)
    (h : |coeff (2*n+1) c| ≤ 1 / ((2*n+1).factorial:ℝ) + a) :
    odd c n ≤ baseline n + a * (441/500)^(2*n+1) := by
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg R_nonneg (2*n+1))).trans ?_
  rw [add_mul, one_div, inv_mul_eq_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ R_nonneg R_bounds.2.le _) ha)

lemma cubic {x y : ℝ} {c : PowerSeries ℝ} (ht : x*y ∈ Set.Icc (0:ℝ) 1)
    (hc : Inverts x y c) :
    ∑ n ∈ range 2, odd c n ≤ ∑ n ∈ range 2, baseline n - (1-x*y)*(11/100) := by
  have h := mul_le_mul_of_nonneg_left R_cubic (sub_nonneg.mpr ht.2)
  norm_num [odd, term, baseline, sum_range_succ, Nat.factorial, (low hc).1, (low hc).2,
    abs_div, abs_of_nonneg ht.1]
  linarith

lemma finite_cost {x y : ℝ} {c : PowerSeries ℝ} (ht : x*y ∈ Set.Icc (0:ℝ) 1)
    (hc : Inverts x y c) (hfin : shortBudget x y c) :
    ∑ n ∈ range 20, odd c n ≤ ∑ n ∈ range 20, baseline n + (1-x*y)*(26/1000-11/100) := by
  have hd := sub_nonneg.mpr ht.2
  have h :
      ∑ j ∈ range 18, odd c (2+j) ≤
      ∑ j ∈ range 18, (baseline (2+j) + (1-x*y) * L (2+j)) := by
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    have hcoef := hfin (2+j) (by omega) (by omega)
    convert weighted_bound (div_nonneg hd (Nat.cast_nonneg _)) hcoef using 1
    unfold L
    ring
  rw [sum_add_distrib, ← mul_sum] at h
  have hsum := mul_le_mul_of_nonneg_left L_cost.le hd
  rw [show (20:ℕ) = 2+18 by rfl, sum_range_add, sum_range_add]
  linarith [cubic ht hc]

end Krivine.Mix
