module

public import Joined.Recover.TiltedRankSum

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1000000 in
/-- Sum the rank-wise transfer estimate. The negative ranks below the
truncation contribute a separate geometric loss. -/
theorem tilted_family_count {Ω : Type*} (S : Finset Ω) (Y : Ω → ℝ)
    (I : Finset ℤ) (f : ℤ → ℝ) {v L W s t δ : ℝ}
    (hv : 0 < v) (hL : 0 < L) (hLv : v ≤ L) (hW : 0 ≤ W) (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hBase : ∀ j ∈ I, f j ≤ W*Real.exp (L*j))
    (hZero : ∀ j ∈ I, s/v < (j : ℝ) → f j=0)
    (hMid : ∀ j ∈ I, -s/v ≤ (j : ℝ) → (j : ℝ) ≤ s/v →
      f j ≤ W*Real.exp (L*j)*(density S (fun X => (j : ℝ)+Y X ≤ t)+δ)) :
    ∑ j ∈ I, f j ≤ W/(1-Real.exp (-L))*
      (Real.exp (-s)+Real.exp (L*t)*expectation S (fun X => Real.exp (-L*Y X))+
        δ*Real.exp (L*(s/v))) := by
  classical
  let D := 1-Real.exp (-L)
  let lo := I.filter (fun j : ℤ => (j : ℝ) < -s/v)
  let mid := I.filter (fun j : ℤ => -s/v ≤ (j : ℝ) ∧ (j : ℝ) ≤ s/v)
  have hD : 0 < D := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL))
  have hA : -s/v ≤ s/v := by
    have h := div_nonneg hs hv.le
    linarith only [h,show -s/v= -(s/v) by ring]
  have hSplit : (∑ j ∈ I, f j) = (∑ j ∈ lo, f j)+(∑ j ∈ mid, f j) := by
    unfold lo mid
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    by_cases hlo : (j : ℝ) < -s/v
    · simp [hlo,not_le.mpr hlo]
    · have hh := le_of_not_gt hlo
      by_cases hhi : (j : ℝ) ≤ s/v
      · simp [hlo,hh,hhi]
      · rw [hZero j hj (lt_of_not_ge hhi)]
        simp [hlo,hhi]
  have hTail := exponential_rank_sum lo hL (fun _ hj => ((mem_filter.mp hj).2).le)
  have hExp : Real.exp (L*(-s/v)) ≤ Real.exp (-s) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hLv (show 0 ≤ s/v by positivity)
    have he : v*(s/v)=s := by field_simp [hv.ne']
    rw [he] at hh
    rw [show L*(-s/v)= -(L*(s/v)) by ring]
    exact neg_le_neg hh
  have hLo : ∑ j ∈ lo, f j ≤ W*Real.exp (-s)/D := by
    have hh := sum_le_sum (s := lo) (fun j hj => hBase j (mem_filter.mp hj).1)
    rw [← mul_sum] at hh
    have h := hTail.trans (div_le_div_of_nonneg_right hExp hD.le)
    exact (hh.trans (mul_le_mul_of_nonneg_left h hW)).trans_eq (by ring)
  have hMid₀ := sum_le_sum (s := mid) (fun j hj => hMid j (mem_filter.mp hj).1
    (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2)
  have hMain := tilted_rank_threshold_bound S Y mid hL (t := t)
  have hErr := exponential_rank_sum mid hL (fun _ hj => (mem_filter.mp hj).2.2)
  have hMid' : ∑ j ∈ mid, f j ≤
      W*(Real.exp (L*t)/D*expectation S (fun X => Real.exp (-L*Y X))+
        δ*(Real.exp (L*(s/v))/D)) := by
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add hMain (mul_le_mul_of_nonneg_left hErr hδ)) hW
    refine hMid₀.trans (le_trans ?_ hh)
    rw [mul_add,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    ring_nf
    rfl
  rw [hSplit]
  exact (add_le_add hLo hMid').trans_eq (by unfold D; ring)

end Window.Recover
