module

public import DomaticStars.FirstFit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # The numerical estimates for the local lemma -/

namespace DomaticStars
open Finset Real

lemma exp_level_le {y : ℝ} (hy : 15 ≤ y) (i : ℕ) :
    (4 : ℝ) ^ i * exp (-(2 ^ i * y)) ≤ exp (-y) * (1 / 2) ^ i := by
  have h1 : (1 : ℝ) + i ≤ 2 ^ i := by
    have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) i
    norm_num at this ⊢; linarith
  have h2 : exp (-(2 ^ i * y)) ≤ exp (-y) * exp (-y) ^ i := by
    rw [← exp_nat_mul, ← exp_add]
    apply exp_le_exp.2
    nlinarith
  have h3 : 4 * exp (-y) ≤ 1 / 2 := by
    have h4 : 16 ≤ exp y := by linarith [add_one_le_exp y]
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos y)]
    linarith
  calc _ ≤ (4 : ℝ) ^ i * (exp (-y) * exp (-y) ^ i) := by gcongr
    _ = exp (-y) * (4 * exp (-y)) ^ i := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

lemma sum_half_le (n : ℕ) : ∑ i ∈ range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have : ∀ n, ∑ i ∈ range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [this]
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  linarith

/-- Lower bound for `exp (y/2)` from the degree assumption. -/
lemma exp_half_ge {k r : ℕ} (hk : 0 < k) (hr : 0 < r) {y : ℝ}
    (hy : 15 + 6 * log k + 2 * log r ≤ y) : 1536 * (k : ℝ) ^ 3 * r ≤ exp (y / 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (1536 : ℝ) ≤ exp (15 / 2) := by
    have h2 : (2.718 : ℝ) ^ 15 ≤ exp 1 ^ 15 := by
      gcongr; linarith [exp_one_gt_d9]
    have h3 : exp 1 ^ 15 = exp (15 / 2) ^ 2 := by
      rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
    have h4 : (1536 : ℝ) ^ 2 ≤ exp (15 / 2) ^ 2 := by
      rw [← h3]; refine le_trans ?_ h2; norm_num
    exact le_of_sq_le_sq h4 (exp_pos _).le
  have h5 : exp (15 / 2 + 3 * log k + log r) = exp (15 / 2) * (k : ℝ) ^ 3 * r := by
    rw [exp_add, exp_add, exp_log hr']
    congr 2
    rw [show 3 * log (k : ℝ) = ((3 : ℕ) : ℝ) * log k by norm_num, exp_nat_mul, exp_log hk']
  calc 1536 * (k : ℝ) ^ 3 * r ≤ exp (15 / 2) * (k : ℝ) ^ 3 * r := by gcongr
    _ = _ := h5.symm
    _ ≤ _ := exp_le_exp.2 (by linarith)

/-- The estimate `σ ≤ 1/(12k)`. -/
lemma sigma_le {δ r k : ℕ} (hk : 0 < k) (hr : 0 < r) {y : ℝ} (hyδ : (δ : ℝ) = 4 * k * y)
    (hy : 15 + 6 * log k + 2 * log r ≤ y) (n : ℕ) :
    ∑ i ∈ range n, (k * lS δ r i : ℝ) * exp (-(2 ^ i * y)) ≤ 1 / (12 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hy15 : 15 ≤ y := by linarith [log_nonneg hk1, log_nonneg hr1]
  have hE := exp_half_ge hk hr hy
  have hy2 : y ≤ exp (y / 2) := by
    have h1 := add_one_le_exp (y / 4)
    have h2 : exp (y / 2) = exp (y / 4) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]; nlinarith [sq_nonneg (y / 4 - 1)]
  have hterm : ∀ i, (k * lS δ r i : ℝ) * exp (-(2 ^ i * y)) ≤
      64 * k ^ 2 * r * y * exp (-y) * (1 / 2) ^ i := by
    intro i
    have : (lS δ r i : ℝ) = 64 * k * r * y * 4 ^ i := by
      unfold lS lD; push_cast; rw [hyδ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    rw [this]
    calc _ = 64 * (k : ℝ) ^ 2 * r * y * (4 ^ i * exp (-(2 ^ i * y))) := by ring
      _ ≤ 64 * (k : ℝ) ^ 2 * r * y * (exp (-y) * (1 / 2) ^ i) := by
          have := exp_level_le hy15 i
          gcongr
      _ = _ := by ring
  set z := exp (y / 2) with hz
  have hz0 : 0 < z := exp_pos _
  have hyz : exp (-y) * z * z = 1 := by rw [hz, ← exp_add, ← exp_add]; norm_num; ring
  calc _ ≤ ∑ i ∈ range n, 64 * (k : ℝ) ^ 2 * r * y * exp (-y) * (1 / 2) ^ i :=
        sum_le_sum fun i _ => hterm i
    _ = 64 * (k : ℝ) ^ 2 * r * y * exp (-y) * ∑ i ∈ range n, (1 / 2 : ℝ) ^ i := (mul_sum _ _ _).symm
    _ ≤ 64 * (k : ℝ) ^ 2 * r * z * exp (-y) * 2 := by
        have := sum_half_le n
        gcongr
    _ = 128 * (k : ℝ) ^ 2 * r / z := by
        rw [eq_div_iff hz0.ne']
        linear_combination (128 * (k : ℝ) ^ 2 * r) * hyz
    _ ≤ 1 / (12 * k) := by
        rw [div_le_div_iff₀ hz0 (by positivity)]
        linarith

lemma one_sub_ge_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) : exp (-(3 / 2 * x)) ≤ 1 - x := by
  have h2 := add_one_le_exp (3 / 2 * x)
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
  refine le_trans ?_ h2
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma pow_miss_le {k m : ℕ} (hk : 0 < k) : (1 - 1 / (k : ℝ)) ^ m ≤ exp (-(m / k)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 - 1 / (k : ℝ) ≤ exp (-(1 / k)) := one_sub_le_exp_neg _
  have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hk1
  calc _ ≤ exp (-(1 / k)) ^ m := pow_le_pow_left₀ h0 h1 m
    _ = _ := by rw [← exp_nat_mul]; congr 1; ring

end DomaticStars
