module

public import Joined.Tree.RepairMoment

@[expose] public section

open Finset

namespace WindowTree

/-- The exact second moment for two independent centered children. -/
theorem independent_centered_second {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ)
    (hn : ∑ x, w x = 1) (hf : ∑ x, w x*f x = 0) (hg : ∑ x, w x*g x = 0) :
    (∑ x, ∑ y, w x*w y*|f x+g y|^(2 : ℝ)) =
      (∑ x, w x*(f x)^2)+(∑ x, w x*(g x)^2) := by
  simp only [Real.rpow_two,sq_abs]
  have he (x y : Ω) : w x*w y*(f x+g y)^2 =
      (w x*(f x)^2)*w y + (2*(w x*f x))*(w y*g y)+w x*(w y*(g y)^2) := by ring
  have hg' (x : Ω) : (∑ y, w x*w y*(f x+g y)^2) =
      w x*(f x)^2+w x*(∑ y, w y*(g y)^2) := by
    simp_rw [he,sum_add_distrib,← mul_sum]
    simp [hn,hg]
  simp_rw [hg',sum_add_distrib]
  rw [← sum_mul,hn,one_mul]

/-- Squared centered norm is at most the second moment about any
reference center. -/
theorem centered_second_le_raw {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ)
    (μ : ℝ) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1) :
    (centeredPowerNorm univ w 2 f)^2 ≤ ∑ x, w x*|f x-μ|^(2 : ℝ) := by
  let a := ∑ x, w x*f x
  let m := ∑ x, w x*(f x-a)^2
  have hm : 0 ≤ m := sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hh (y : ℝ) : |y|^(2 : ℝ) = y^2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,sq_abs]
  simp only [hh,centeredPowerNorm,weightedPowerNorm]
  change (m^(1/(2 : ℝ)))^2 ≤ _
  rw [← Real.rpow_natCast,← Real.rpow_mul hm,show (1/(2:ℝ))*((2:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
  have he (x : Ω) : w x*(f x-μ)^2 =
      w x*(f x-a)^2+2*(a-μ)*(w x*f x)-((a^2-μ^2)*w x) := by ring
  simp_rw [he,sum_sub_distrib,sum_add_distrib,← mul_sum,hn,mul_one]
  change m ≤ m+2*(a-μ)*a-(a^2-μ^2)
  nlinarith only [sq_nonneg (a-μ)]

end WindowTree
