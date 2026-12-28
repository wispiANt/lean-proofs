module

public import Joined.Tree.CurvatureOverlapBound
public import Joined.Tree.CurvatureSharedPositionLaw

@[expose] public section

open Finset Last.Lev WindowSlices Window MeasureTheory
open scoped BigOperators FourierTransform Pointwise

namespace WindowTree

/-- The overlap signed mass applies to an arbitrary joint
test, including a smooth function of the sum of both scores. -/
theorem curvature_overlap_signed_joint {n k l : ℕ} (F : Row n → Row n → ℝ) :
    (∑ p ∈ productSlice n n k l, overlapSignedWeight k l p.1 p.2*F p.1 p.2) =
      𝔼 X ∈ slice n k,
        ((𝔼 Y ∈ overlapSlice X l 1, F X Y)-(𝔼 Y ∈ Xᶜ.powersetCard l, F X Y)) := by
  have hzero (X : Row n) : overlapSlice X l 0 = Xᶜ.powersetCard l := by
    ext Y
    simp only [overlapSlice,Window.slice,mem_filter,mem_powersetCard,subset_univ,true_and,card_eq_zero]
    rw [and_comm,← disjoint_iff_inter_eq_empty,disjoint_comm,← subset_compl_iff_disjoint_right]
  simp only [productSlice,sum_product,overlapSignedWeight,sub_mul,mul_assoc,← mul_sum]
  have h (j : ℕ) (X : Row n) :
      (∑ Y ∈ slice n l, (if Y ∈ overlapSlice X l j then 1/((overlapSlice X l j).card : ℝ) else 0)*F X Y) =
        𝔼 Y ∈ overlapSlice X l j, F X Y := by
    rw [expect_eq_sum_div_card]
    simp only [div_eq_inv_mul,one_div,one_mul,ite_mul,zero_mul,← sum_filter,mul_sum]
    refine sum_congr ?_ fun _ _ => ?_
    · ext Y
      simp only [overlapSlice,mem_filter]
      tauto
    · rw [mul_one]
  simp_rw [sum_sub_distrib,h,hzero,expect_eq_sum_div_card,one_div,div_eq_inv_mul]
  rw [← sum_sub_distrib]

/-- The uncorrected part of the adjacent-split comparison with
the one-overlap and disjoint conditional row laws exposed. -/
theorem curvature_inside_overlap_smooth {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hsize : (k : ℝ)+l ≤ (4/5 : ℝ)*n)
    (hcomp₁ : (k : ℝ) ≤ 6*l) (hcomp₂ : (l : ℝ) ≤ 6*k)
    (F G X Y : Row n → ℝ) (hF : ∀ U, |F U| ≤ 1) (hG : ∀ U, |G U| ≤ 1)
    (h : ℝ → ℝ) (hd : ContDiff ℝ 2 (fun x => (h x : ℂ)))
    (hs : HasCompactSupport (fun x => (h x : ℂ))) :
    let T (U V : Row n) := F U*G V*h (X U+Y V)
    let H : ℝ → ℂ := fun x => h x
    |(𝔼 U ∈ slice n k, 𝔼 V ∈ overlapSlice U l 1, T U V)-
      (𝔼 U ∈ slice n k, 𝔼 V ∈ Uᶜ.powersetCard l, T U V)| ≤
      (800/((k : ℝ)+l))*(∫ t, ‖𝓕 H t‖) := by
  intro T H
  have H' := curvature_one_overlap_weight hk hl hsize hcomp₁ hcomp₂ F G X Y
    (fun U _ => hF U) (fun U _ => hG U) H hd hs
  simp only [H,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,mul_assoc] at H'
  rw [curvature_overlap_signed_joint (fun U V => F U*(G V*h (X U+Y V))),expect_sub_distrib] at H'
  simpa only [T,H,mul_assoc] using H'

end WindowTree
