module

public import Joined.Recover.RankSlope

@[expose] public section

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- The positive fixed-width slope is comparable to the local tilt.
These constants suffice for the local rank tail sums. -/
theorem local_slope_bounds {a : Parameters} (b : Split a)
    (hr : 16 ≤ a.r) (hk : 0 < b.K) (hk' : b.K < b.m) (hg : 0 < b.g) (hg' : b.g < b.N)
    {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/16)
    (hα₀ : 3*v/4 ≤ b.α) (hα₁ : b.α ≤ 5*v/4)
    (hβ₀ : 3*v/4 ≤ b.β) (hβ₁ : b.β ≤ 5*v/4) :
    v ≤ centeredRankSlope b ∧ centeredRankSlope b ≤ 3*v := by
  let α := b.α
  let β := b.β
  let R := (a.r : ℝ)
  have hrR : 16 ≤ R := by dsimp [R]; exact_mod_cast hr
  change 3*v/4 ≤ α at hα₀
  change α ≤ 5*v/4 at hα₁
  change 3*v/4 ≤ β at hβ₀
  change β ≤ 5*v/4 at hβ₁
  have hαp : 0 < α := by linarith
  have hβp : 0 < β := by linarith
  have hα8 : α ≤ 1/8 := by linarith
  have hβ8 : β ≤ 1/8 := by linarith
  let y := (α+β)/(R-1-β)
  have hden : 14 ≤ R-1-β := by linarith
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hSlope : centeredRankSlope b = Real.log (1+β)-Real.log (1-α)+Real.log (1+y) := by
    rw [rank_slope_identity b (by omega) hk hk' hg hg']
    change Real.log ((1+β)/(1-α))+Real.log (1+y) = _
    rw [Real.log_div (by positivity) (by linarith : 1-α ≠ 0)]
  have hNα : α ≤ -Real.log (1-α) := by
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < 1-α)
    linarith only [hh]
  have hNα' : -Real.log (1-α) ≤ α/(1-α) := by
    have hh := Real.log_le_sub_one_of_pos (one_div_pos.mpr (by linarith : 0 < 1-α))
    rw [one_div,Real.log_inv,show (1-α)⁻¹-1=α/(1-α) by field_simp [show (1-α) ≠ 0 by linarith]; ring] at hh
    exact hh
  have hβL : (2/3)*β ≤ Real.log (1+β) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hβp.le)
    rw [le_div_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right hβ8 hβp.le]
  have hβU : Real.log (1+β) ≤ β := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+β)
    linarith only [hh]
  have hyL : 0 ≤ Real.log (1+y) := Real.log_nonneg (by linarith)
  have hyU : Real.log (1+y) ≤ y := by
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+y)
    linarith only [hh]
  have hy' : y ≤ (α+β)/14 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hα' : α/(1-α) ≤ (8/7)*α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right hα8 hαp.le]
  rw [hSlope]
  constructor
  · linarith only [hNα,hβL,hyL,hα₀,hβ₀,hv]
  · linarith only [hNα',hβU,hyU,hy',hα',hα₁,hβ₁,hv]

end Window.Recover
