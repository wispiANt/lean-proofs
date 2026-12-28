module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

private theorem trial_averaged_derivative {Ω : Type*} (orders : Finset Ω)
    (t : Ω → ℝ) (F D : ℝ → ℝ → ℝ)
    (hF : ∀ x w, @HasDerivAt ℝ _ ℝ _ _ _ (ContinuousSMul.mk continuous_mul)
      (F x) (D x w) w) (w : ℝ) :
    HasDerivAt (fun z => (𝔼 b ∈ orders, F (t b) z) - z)
      ((𝔼 b ∈ orders, D (t b) w) - 1) w := by
  have hsum : HasDerivAt (fun z => ∑ b ∈ orders, F (t b) z)
      (∑ b ∈ orders, D (t b) w) w := HasDerivAt.fun_sum fun b _ => hF (t b) w
  simpa only [expect_eq_sum_div_card, div_eq_inv_mul] using
    (hsum.const_mul (orders.card : ℝ)⁻¹).fun_sub (hasDerivAt_id' w)

/-- If the derivative averages to one up to the conditional error,
the conditional mean of the scaled one-rank increment has the same error. -/
theorem trial_central_increment_calibration {Ω : Type*}
    (orders : Finset Ω) (t : Ω → ℝ) (F D : ℝ → ℝ → ℝ)
    (P s err : ℝ) (hP : 0 < P)
    (hF : ∀ x w, @HasDerivAt ℝ _ ℝ _ _ _ (ContinuousSMul.mk continuous_mul)
      (F x) (D x w) w)
    (herr : ∀ w, |(𝔼 b ∈ orders, D (t b) w) - 1| ≤ err) :
    |(𝔼 b ∈ orders, P * (F (t b) (s + 1 / P) - F (t b) s)) - 1| ≤ err := by
  let H (w : ℝ) := (𝔼 b ∈ orders, F (t b) w) - w
  have hderiv (w : ℝ) : HasDerivAt H ((𝔼 b ∈ orders, D (t b) w) - 1) w :=
    trial_averaged_derivative orders t F D hF w
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := (Set.univ : Set ℝ))
    (fun w _ => (hderiv w).differentiableAt)
    (fun w _ => by rw [(hderiv w).deriv, Real.norm_eq_abs]; exact herr w)
    convex_univ (Set.mem_univ s) (Set.mem_univ (s + 1 / P))
  have h' : |H (s + 1 / P) - H s| ≤ err * (1 / P) := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hP)] using h
  rw [← mul_expect, expect_sub_distrib]
  have hEq : P * (H (s + 1 / P) - H s) =
      P * ((𝔼 b ∈ orders, F (t b) (s + 1 / P)) - (𝔼 b ∈ orders, F (t b) s)) - 1 := by
    dsimp only [H]
    field_simp
    ring
  rw [← hEq, abs_mul, abs_of_pos hP]
  calc
    _ ≤ P * (err * (1 / P)) := mul_le_mul_of_nonneg_left h' hP.le
    _ = err := by field_simp

/-- On an aggregate, the total score is fixed. A uniform error bound on
the conditional derivative controls the conditional primitive at the
negative total score. The linear term then cancels on averaging. -/
theorem trial_centered_baseline {Γ Ω : Type*}
    (aggregates : Finset Γ) (orders : Γ → Finset Ω)
    (t : Γ → Ω → ℝ) (s err : Γ → ℝ) (F D : ℝ → ℝ → ℝ)
    (horders : ∀ a ∈ aggregates, (orders a).Nonempty)
    (hcenter : (𝔼 a ∈ aggregates, s a) = 0)
    (hzero : ∀ x, F x 0 = 0)
    (hF : ∀ x w, @HasDerivAt ℝ _ ℝ _ _ _ (ContinuousSMul.mk continuous_mul)
      (F x) (D x w) w)
    (herr : ∀ a ∈ aggregates, ∀ w, |(𝔼 b ∈ orders a, D (t a b) w) - 1| ≤ err a) :
    (𝔼 a ∈ aggregates, 𝔼 b ∈ orders a, F (t a b) (-s a)) ^ 2 ≤
      (𝔼 a ∈ aggregates, err a ^ 2) * (𝔼 a ∈ aggregates, s a ^ 2) := by
  let H (a : Γ) (w : ℝ) := (𝔼 b ∈ orders a, F (t a b) w) - w
  have hderiv (a : Γ) (w : ℝ) :
      HasDerivAt (H a) ((𝔼 b ∈ orders a, D (t a b) w) - 1) w :=
    trial_averaged_derivative (orders a) (t a) F D hF w
  have hlocal (a : Γ) (ha : a ∈ aggregates) : |H a (-s a)| ≤ err a * |s a| := by
    have hH0 : H a 0 = 0 := by simp only [H, hzero, expect_const (horders a ha), sub_zero]
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := (Set.univ : Set ℝ)) (fun w _ => (hderiv a w).differentiableAt)
      (fun w _ => by rw [(hderiv a w).deriv, Real.norm_eq_abs]; exact herr a ha w)
      (convex_univ) (Set.mem_univ 0) (Set.mem_univ (-s a))
    simpa only [hH0, sub_zero, Real.norm_eq_abs, abs_neg] using h
  have hcancel : (𝔼 a ∈ aggregates, H a (-s a)) =
      𝔼 a ∈ aggregates, 𝔼 b ∈ orders a, F (t a b) (-s a) := by
    simp only [H, expect_sub_distrib, expect_neg_distrib, hcenter, neg_zero, sub_zero]
  rw [← hcancel]
  calc
    _ = |𝔼 a ∈ aggregates, H a (-s a)| ^ 2 := (sq_abs _).symm
    _ ≤ (𝔼 a ∈ aggregates, |err a| * |s a|) ^ 2 := by
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      refine (abs_expect_le _ _).trans (expect_le_expect fun a ha => ?_)
      exact (hlocal a ha).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    _ ≤ _ := by
      simpa only [sq_abs] using expect_mul_sq_le_sq_mul_sq aggregates
        (fun a => |err a|) (fun a => |s a|)

end Window.Pairs
