module

public import Joined.Location.RankTransfer

@[expose] public section

namespace Window.Location

open Finset

/-- The improved-mean comparison in §20.1. The likelihood estimate is
required only on the central ranks. Errors on the remaining ranks are bounded
by their masses under the two respective laws. -/
theorem improved_mean_of_central_likelihood {Ω : Type*} [DecidableEq Ω]
    (ranks central : Finset Ω) (w w' diff offset : Ω → ℝ) (a b : ℝ)
    (hcentral : central ⊆ ranks) (ha : 0 ≤ a)
    (hw : ∀ j ∈ ranks, 0 ≤ w j) (hw' : ∀ j ∈ ranks, 0 ≤ w' j)
    (hdiff : ∀ j ∈ ranks, |diff j| ≤ 1)
    (hmass : ∑ j ∈ central, w' j ≤ 1)
    (hdom : 0 ≤ ∑ j ∈ ranks, w j * diff j)
    (hRatio : ∀ j ∈ central, |w j - w' j| ≤ w' j * (a + b * |offset j|)) :
    -(a + b * (∑ j ∈ central, w' j * |offset j| * |diff j|) +
        (∑ j ∈ ranks \ central, w j) + (∑ j ∈ ranks \ central, w' j)) ≤
      ∑ j ∈ ranks, w' j * diff j := by
  have htrim : (∑ j ∈ central, w' j * |diff j|) ≤ 1 :=
    (sum_le_sum fun j hj => by
      simpa using mul_le_mul_of_nonneg_left (hdiff j (hcentral hj)) (hw' j (hcentral hj))).trans hmass
  have hchange := (abs_le.mp (central_reweight central w w' diff offset a b hRatio)).2
  have hmul : a * (∑ j ∈ central, w' j * |diff j|) ≤ a :=
    (mul_le_mul_of_nonneg_left htrim ha).trans_eq (mul_one _)
  have htail : (∑ j ∈ ranks \ central, w j * diff j) ≤ ∑ j ∈ ranks \ central, w j := by
    apply sum_le_sum
    intro j hj
    have hj' := (mem_sdiff.mp hj).1
    simpa using mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hdiff j hj')) (hw j hj')
  have htail' : -(∑ j ∈ ranks \ central, w' j) ≤ ∑ j ∈ ranks \ central, w' j * diff j := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro j hj
    have hj' := (mem_sdiff.mp hj).1
    rw [← mul_neg_one]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hdiff j hj')).1 (hw' j hj')
  have hsplit := sum_sdiff hcentral (f := fun j => w j * diff j)
  have hsplit' := sum_sdiff hcentral (f := fun j => w' j * diff j)
  linarith only [hchange, hmul, htail, htail', hsplit, hsplit', hdom]

end Window.Location
