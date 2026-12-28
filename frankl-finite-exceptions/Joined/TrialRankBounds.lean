module

public import Joined.TrialRankWeight

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_rank_weight_bounds {α β : Type*} (c : α → ℝ) (d : β → ℝ)
    (P : ℝ) (hP : 0 < P) (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (C decay : ℝ)
    (hF : AllowedWeight F v C decay) (z : ℤ) (X Y : Finset α) (U V : Finset β) :
    0 ≤ trialRankWeight c d P F z X Y U V ∧ trialRankWeight c d P F z X Y U V ≤ C := by
  let t := trialPartScore c d P X U - trialPartScore c d P Y V
  let w := (z : ℝ)/P - trialPartScore c d P X U - trialPartScore c d P Y V
  have hd := (hF.2.1 t).2
  obtain ⟨u,_,he⟩ := exists_deriv_eq_slope (F t) (show w-1/P < w by
    exact sub_lt_self _ (by positivity)) hd.continuous.continuousOn hd.differentiableOn
  have hid : trialRankWeight c d P F z X Y U V = deriv (F t) u := by
    rw [he,sub_sub_cancel]
    change P * (F t w - F t (w-1/P)) = (F t w - F t (w-1/P)) / (1/P)
    simp only [one_div, div_inv_eq_mul]
    ring
  rw [hid]
  have h0 := hF.2.2.1 t u
  have hu := hF.2.2.2.2.2.1 0 (by decide) t u
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg h0] at hu
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (h0.trans hu) (Real.exp_pos _)
  refine ⟨h0,hu.trans (mul_le_of_le_one_right hC ?_)⟩
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hF.1.le (sq_nonneg _)))

end Window.Pairs
