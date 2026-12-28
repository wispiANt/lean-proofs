module

public import Joined.Recover.LocalSlopeBounds

@[expose] public section

namespace Window.Recover

/-- An upper error bound for the linear approximation of the fixed-cut
slope. Keeping the finite denominators explicit gives uniformity in the cut. -/
theorem rank_slope_upper_error {a : Parameters} (b : Split a)
    (hr : 2 ≤ a.r) (hk : 0 < b.K) (hk' : b.K < b.m) (hg : 0 < b.g) (hg' : b.g < b.N)
    (hα : 0 ≤ b.α) (hα' : b.α ≤ 1/2) (hβ : 0 ≤ b.β)
    (hden : 0 < (a.r : ℝ)-1-b.β) :
    centeredRankSlope b ≤ b.α+b.β+2*b.α^2+(b.α+b.β)/((a.r : ℝ)-1-b.β) := by
  let α := b.α
  let β := b.β
  let y := (α+β)/((a.r : ℝ)-1-β)
  have hp : 0 < 1-α := by linarith only [hα']
  have hy : 0 ≤ y := div_nonneg (add_nonneg hα hβ) hden.le
  have hS : centeredRankSlope b = Real.log (1+β)-Real.log (1-α)+Real.log (1+y) := by
    rw [rank_slope_identity b (by omega) hk hk' hg hg']
    change Real.log ((1+β)/(1-α))+Real.log (1+y) = _
    rw [Real.log_div (by positivity) hp.ne']
  have hβU : Real.log (1+β) ≤ β := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1+β by positivity)
    linarith only [hh]
  have hyU : Real.log (1+y) ≤ y := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1+y by positivity)
    linarith only [hh]
  have hαU : -Real.log (1-α) ≤ α+2*α^2 := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hh
    have he : (1-α)⁻¹-1 = α+α^2/(1-α) := by
      field_simp [hp.ne']
      ring
    rw [he] at hh
    have hq : α^2/(1-α) ≤ 2*α^2 := by
      rw [div_le_iff₀ hp]
      have hz : 1 ≤ 2*(1-α) := by linarith only [hα']
      nlinarith only [mul_le_mul_of_nonneg_left hz (sq_nonneg α)]
    linarith only [hh,hq]
  rw [hS]
  change Real.log (1+β)-Real.log (1-α)+Real.log (1+y) ≤ α+β+2*α^2+y
  linarith only [hβU,hyU,hαU]

end Window.Recover
