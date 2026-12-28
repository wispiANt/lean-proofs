module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.NormNum

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Finite interpolation at the exponent (256/127>2) used in §2.9.
No normalization of the weights is required. -/
theorem overlap_moment_interpolation {Ω : Type*} [Fintype Ω]
    (μ f : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) :
    (∑ x, μ x * |f x| ^ (256/127 : ℝ)) ≤
      (∑ x, μ x * (f x)^2) ^ (126/127 : ℝ) *
      (∑ x, μ x * (f x)^4) ^ (1/127 : ℝ) := by
  let A (x : Ω) := (μ x * (f x)^2) ^ (126/127 : ℝ)
  let B (x : Ω) := (μ x * (f x)^4) ^ (1/127 : ℝ)
  have hpq : Real.HolderConjugate (127/126 : ℝ) 127 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hA (x : Ω) : A x ^ (127/126 : ℝ) = μ x * (f x)^2 := by
    unfold A
    rw [← Real.rpow_mul (mul_nonneg (hμ x) (sq_nonneg _))]
    norm_num
  have hB (x : Ω) : B x ^ (127 : ℝ) = μ x * (f x)^4 := by
    unfold B
    rw [← Real.rpow_mul (mul_nonneg (hμ x) (by positivity))]
    norm_num
  have hAB (x : Ω) : μ x * |f x| ^ (256/127 : ℝ) = A x * B x := by
    have h2 : (f x)^2 = |f x| ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,sq_abs]
    have h4 : (f x)^4 = |f x| ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp only [show (4 : ℕ) = 2*2 by decide, pow_mul, sq_abs]
    unfold A B
    rw [h2,h4, Real.mul_rpow (hμ x) (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (hμ x) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg (hμ x) (by norm_num) (by norm_num),
      ← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  rw [sum_congr rfl (fun x _ => hAB x)]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset Ω)) hpq
    (fun x _ => show 0 ≤ A x from Real.rpow_nonneg (mul_nonneg (hμ x) (sq_nonneg _)) _)
    (fun x _ => show 0 ≤ B x from Real.rpow_nonneg (mul_nonneg (hμ x) (by positivity)) _)
  simp only [hA,hB] at h
  convert h using 2 <;> norm_num

end WindowSlices
