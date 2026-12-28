module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- A one-step conditional drift estimate from the linear and quadratic
Taylor bounds. It is applied with base equal to the score of the
currently observed row. -/
theorem weighted_taylor_drift (S : Finset Ω) (μ Δ : Ω → ℝ)
    (f : ℝ → ℝ) (x derivative C : ℝ) (hμ : ∀ a ∈ S, 0 ≤ μ a)
    (htaylor : ∀ a ∈ S, |f (x + Δ a) - f x - derivative * Δ a| ≤ C * (Δ a)^2) :
    |∑ a ∈ S, μ a * (f (x + Δ a) - f x)| ≤
      |derivative| * |∑ a ∈ S, μ a * Δ a| + C * (∑ a ∈ S, μ a * (Δ a)^2) := by
  let E (a : Ω) := f (x + Δ a) - f x - derivative * Δ a
  have he (a : Ω) : μ a * (f (x + Δ a) - f x) =
      derivative * (μ a * Δ a) + μ a * E a := by dsimp [E]; ring
  rw [sum_congr rfl (fun a _ => he a), sum_add_distrib, ← mul_sum]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine add_le_add_right ((abs_sum_le_sum_abs _ _).trans ?_) _
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [abs_mul, abs_of_nonneg (hμ a ha), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (htaylor a ha) (hμ a ha)

private theorem weighted_abs_product (S : Finset Ω) (μ f g : Ω → ℝ)
    (hμ : ∀ a ∈ S, 0 ≤ μ a) :
    (∑ a ∈ S, μ a * (|f a| * |g a|)) ≤
      Real.sqrt (∑ a ∈ S, μ a * (f a)^2) * Real.sqrt (∑ a ∈ S, μ a * (g a)^2) := by
  let u := fun a => Real.sqrt (μ a) * |f a|
  let v := fun a => Real.sqrt (μ a) * |g a|
  have hu (a : Ω) (ha : a ∈ S) : (u a)^2 = μ a * (f a)^2 := by
    simp [u, mul_pow, Real.sq_sqrt (hμ a ha), sq_abs]
  have hv (a : Ω) (ha : a ∈ S) : (v a)^2 = μ a * (g a)^2 := by
    simp [v, mul_pow, Real.sq_sqrt (hμ a ha), sq_abs]
  have huv (a : Ω) (ha : a ∈ S) : u a * v a = μ a * (|f a| * |g a|) := by
    dsimp [u, v]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hμ a ha)]
  have h := Real.sum_mul_le_sqrt_mul_sqrt S u v
  rwa [sum_congr rfl huv, sum_congr rfl hu, sum_congr rfl hv] at h

/-- The drift of a product of the cutoff field and a smooth score test.
The mixed increment is bounded with the weighted second moments. -/
theorem curvature_product_drift (S : Finset Ω) (μ Δ ΔF : Ω → ℝ)
    (w : ℝ → ℝ) (x F derivative C L : ℝ) (hL : 0 ≤ L)
    (hμ : ∀ a ∈ S, 0 ≤ μ a)
    (htaylor : ∀ a ∈ S, |w (x + Δ a) - w x - derivative * Δ a| ≤ C * (Δ a)^2)
    (hlip : ∀ a ∈ S, |w (x + Δ a) - w x| ≤ L * |Δ a|) :
    |∑ a ∈ S, μ a * ((F + ΔF a) * w (x + Δ a) - F * w x)| ≤
      |F| * (|derivative| * |∑ a ∈ S, μ a * Δ a| + C * (∑ a ∈ S, μ a * (Δ a)^2)) +
      |w x| * |∑ a ∈ S, μ a * ΔF a| +
      L * (Real.sqrt (∑ a ∈ S, μ a * (ΔF a)^2) * Real.sqrt (∑ a ∈ S, μ a * (Δ a)^2)) := by
  let D (a : Ω) := w (x + Δ a) - w x
  have hpoint (a : Ω) :
      μ a * ((F + ΔF a) * w (x + Δ a) - F * w x) =
        F * (μ a * D a) + w x * (μ a * ΔF a) + μ a * (ΔF a * D a) := by
    dsimp [D]; ring
  have hmixed : |∑ a ∈ S, μ a * (ΔF a * D a)| ≤
      L * (Real.sqrt (∑ a ∈ S, μ a * (ΔF a)^2) * Real.sqrt (∑ a ∈ S, μ a * (Δ a)^2)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ a ∈ S, L * (μ a * (|ΔF a| * |Δ a|)) := by
        refine sum_le_sum fun a ha => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hμ a ha)]
        have h := mul_le_mul_of_nonneg_left (hlip a ha) (mul_nonneg (hμ a ha) (abs_nonneg (ΔF a)))
        nlinarith only [h]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (weighted_abs_product S μ ΔF Δ hμ) hL
  rw [sum_congr rfl (fun a _ => hpoint a), sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) hmixed)
  rw [abs_mul, abs_mul]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (weighted_taylor_drift S μ Δ w x derivative C hμ htaylor) (abs_nonneg _)) _

/-- Removing the distant portion of the score in §24.6(a), using the
fact that the clipped cutoff stays within two clip widths of its mean. -/
theorem curvature_far_score (S : Finset Ω) (μ T Z R : Ω → ℝ) (m M : ℝ)
    (hμ : ∀ a ∈ S, 0 ≤ μ a)
    (hclip : ∀ a ∈ S, |T a - m| ≤ 2*M) :
    (∑ a ∈ S.filter (fun a => 4*M < |Z a|), μ a * (|R a| * |Z a|)) ≤
      2 * (Real.sqrt (∑ a ∈ S, μ a * (R a)^2) *
        Real.sqrt (∑ a ∈ S, μ a * (T a - m - Z a)^2)) := by
  let P := S.filter (fun a => 4*M < |Z a|)
  have hZ (a : Ω) (ha : a ∈ P) : |Z a| ≤ 2 * |T a - m - Z a| := by
    have ha' := mem_filter.mp ha
    have h' : |Z a| ≤ |T a - m| + |T a - m - Z a| := by
      have h'' := abs_add_le (T a - m) (-(T a - m - Z a))
      rw [abs_neg, show T a - m + -(T a - m - Z a) = Z a by ring] at h''
      exact h''
    linarith [hclip a ha'.1, ha'.2]
  have hsub : P ⊆ S := filter_subset _ _
  calc
    _ ≤ ∑ a ∈ P, 2 * (μ a * (|R a| * |T a - m - Z a|)) := by
      refine sum_le_sum fun a ha => ?_
      have h := mul_le_mul_of_nonneg_left (hZ a ha) (show 0 ≤ μ a * |R a| by
        exact mul_nonneg (hμ a (hsub ha)) (abs_nonneg _))
      nlinarith only [h]
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (weighted_abs_product P μ R (fun a => T a - m - Z a) (fun a ha => hμ a (hsub ha))).trans
        (mul_le_mul (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub
          (fun a ha _ => mul_nonneg (hμ a ha) (sq_nonneg _))))
          (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub
          (fun a ha _ => mul_nonneg (hμ a ha) (sq_nonneg _))))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end WindowTree
