module

public import Mathlib.Algebra.Order.Chebyshev
public import Joined.Location.RankMoments

@[expose] public section

namespace Window.Location

open Finset

/-- Central normalization uses the signed first moment. The tail
charge is bounded by the square root of the omitted mass times the
full second moment. -/
theorem central_signed_rank_moments {Ω : Type*} [DecidableEq Ω]
    (S T : Finset Ω) (w z : Ω → ℝ) (hT : T ⊆ S) (hw : ∀ j ∈ S, 0 ≤ w j) :
    let E := ∑ j ∈ S \ T, w j
    let m := ∑ j ∈ S, w j*z j
    let V := ∑ j ∈ S, w j*(z j)^2
    |∑ j ∈ T, w j*z j| ≤ |m| + √(E*V) ∧
      ∑ j ∈ T, w j*(z j)^2 ≤ V := by
  intro E m V
  have hE : 0 ≤ E := sum_nonneg fun j hj => hw j (mem_sdiff.mp hj).1
  have hV : 0 ≤ V := sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg _)
  have hVb : (∑ j ∈ S \ T, w j*(z j)^2) ≤ V :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j hj _ => mul_nonneg (hw j hj) (sq_nonneg _))
  have hVt : (∑ j ∈ T, w j*(z j)^2) ≤ V :=
    sum_le_sum_of_subset_of_nonneg hT (fun j hj _ => mul_nonneg (hw j hj) (sq_nonneg _))
  refine ⟨?_,hVt⟩
  have hSplit : (∑ j ∈ T, w j*z j) = m-(∑ j ∈ S \ T, w j*z j) := by
    have h := sum_sdiff hT (f := fun j => w j*z j)
    change _ + _ = m at h
    linarith only [h]
  have hC := sum_mul_sq_le_sq_mul_sq (S \ T) (fun j => √(w j)) (fun j => √(w j)*z j)
  have hA (j : Ω) (hj : j ∈ S \ T) : (√(w j))^2 = w j := Real.sq_sqrt (hw j (mem_sdiff.mp hj).1)
  have he₁ (j : Ω) (hj : j ∈ S \ T) : √(w j)*(√(w j)*z j) = w j*z j := by
    rw [← mul_assoc,← sq,hA j hj]
  have he₂ (j : Ω) (hj : j ∈ S \ T) : (√(w j)*z j)^2 = w j*(z j)^2 := by
    rw [mul_pow,hA j hj]
  rw [sum_congr rfl he₁,sum_congr rfl hA,sum_congr rfl he₂] at hC
  have hTail : |∑ j ∈ S \ T, w j*z j| ≤ √(E*V) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
    rw [sq_abs,Real.sq_sqrt (mul_nonneg hE hV)]
    exact hC.trans (mul_le_mul_of_nonneg_left hVb hE)
  rw [hSplit]
  exact (abs_sub _ _).trans (add_le_add_right hTail _)

end Window.Location
