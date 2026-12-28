module

public import Joined.Recover.RankSlope

@[expose] public section

namespace Window.Recover

noncomputable def tiltIncrement (A L x : ℝ) : ℝ := A*(Real.exp (L*x)-1)-L*x

/-- Algebra at the two endpoints of the tilt, using the exact odds at
the reference rank. -/
theorem tilt_endpoint_sum {a : Parameters} (b : Split a) (hr : 0 < a.r)
    (hK : 0 < b.K) (hKm : b.K < b.m) (hg : 0 < b.g) (hgN : b.g < b.N)
    (hα : 0 ≤ b.α) (hα' : b.α < 1) (hβ : 0 ≤ b.β)
    (hβ' : 1+b.β < (a.r : ℝ)) :
    let y := (b.α+b.β)/((a.r : ℝ)-1-b.β)
    let L := centeredRankSlope b
    tiltIncrement (1-b.α) L 1 + tiltIncrement (1+b.β) (-L) 1 =
      y*((1+b.β)-(1-b.α)/(1+y)) := by
  dsimp
  let α := b.α
  let β := b.β
  let y := (α+β)/((a.r : ℝ)-1-β)
  let L := centeredRankSlope b
  have hA : 0 < 1-α := by linarith only [hα']
  have hB : 0 < 1+β := by linarith only [hβ]
  have hD : 0 < (a.r : ℝ)-1-β := by linarith only [hβ']
  have hy : 0 ≤ y := div_nonneg (add_nonneg hα hβ) hD.le
  have hy' : 0 < 1+y := by positivity
  have hL : L = Real.log ((1+β)/(1-α))+Real.log (1+y) :=
    rank_slope_identity b hr hK hKm hg hgN
  have he : Real.exp L = (1+β)/(1-α)*(1+y) := by
    rw [hL,Real.exp_add,Real.exp_log (div_pos hB hA), Real.exp_log hy']
  change tiltIncrement (1-α) L 1+tiltIncrement (1+β) (-L) 1 =
    y*((1+β)-(1-α)/(1+y))
  unfold tiltIncrement
  simp only [mul_one]
  rw [Real.exp_neg,he]
  field_simp [hA.ne',hB.ne',hy'.ne'] <;> ring

end Window.Recover
