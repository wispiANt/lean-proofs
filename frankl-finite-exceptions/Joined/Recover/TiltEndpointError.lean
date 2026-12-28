module

public import Joined.Recover.HitProfileBounds
public import Joined.Recover.TiltEndpoints

@[expose] public section

namespace Window.Recover

set_option maxHeartbeats 1000000 in
/-- The endpoint errors in the tilt profile, including the quadratic
cancellation between the inside and outside parameters. -/
theorem tilt_endpoint_error {a : Parameters} (b : Split a) (hr : 0 < a.r)
    (hK : 0 < b.K) (hKm : b.K < b.m) (hg : 0 < b.g) (hgN : b.g < b.N)
    (hα : 0 ≤ b.α) (hα' : b.α ≤ 1/2) (hβ : 0 ≤ b.β) (hβ' : b.β ≤ 1/2)
    (hden : 0 < (a.r : ℝ)-1-b.β) :
    let y := (b.α+b.β)/((a.r : ℝ)-1-b.β)
    let L := centeredRankSlope b
    let E := |b.β^2-b.α^2|/2+2*(b.α^3+b.β^3)+b.β*y+y^2
    |tiltIncrement (1-b.α) L 1| ≤ E ∧
      tiltIncrement (1+b.β) (-L) 1 ≤ E+y*(b.α+b.β+y) := by
  dsimp only
  let α := b.α
  let β := b.β
  let y := (α+β)/((a.r : ℝ)-1-β)
  let L := centeredRankSlope b
  let E := |β^2-α^2|/2+2*(α^3+β^3)+β*y+y^2
  have hpA : 0 < 1-α := by linarith only [hα']
  have hpB : 0 < 1+β := by linarith only [hβ]
  have hy : 0 ≤ y := div_nonneg (add_nonneg hα hβ) hden.le
  have hy' : 0 < 1+y := by positivity
  have hL : L=Real.log (1+β)-Real.log (1-α)+Real.log (1+y) := by
    unfold L
    rw [rank_slope_identity b hr hK hKm hg hgN]
    change Real.log ((1+β)/(1-α))+Real.log (1+y)=_
    rw [Real.log_div hpB.ne' hpA.ne']
  have hExp : (1-α)*Real.exp L=(1+β)*(1+y) := by
    rw [hL,Real.exp_add,Real.exp_sub,Real.exp_log hpB,Real.exp_log hpA,
      Real.exp_log hy']
    field_simp [hpA.ne'] <;> ring
  have e₁ := log_one_sub_quadratic_error (x := α) (by rwa [abs_of_nonneg hα])
  have e₂ := log_one_sub_quadratic_error (x := -β) (by rwa [abs_neg,abs_of_nonneg hβ])
  rw [abs_of_nonneg hα] at e₁
  rw [abs_neg,abs_of_nonneg hβ,sub_neg_eq_add,neg_sq] at e₂
  have hyU : Real.log (1+y) ≤ y := by linarith only [Real.log_le_sub_one_of_pos hy']
  have hyL : y-y^2 ≤ Real.log (1+y) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hy)
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hy (sq_nonneg y),sq_nonneg y]
  have hf : tiltIncrement (1-α) L 1 = α+β-(Real.log (1+β)-Real.log (1-α))+
      ((1+β)*y-Real.log (1+y)) := by
    unfold tiltIncrement
    simp only [mul_one]
    rw [mul_sub,hExp]
    linarith only [hL,show (1+β)*(1+y)=1+β+(1+β)*y by ring]
  have hB := abs_le.mp e₁
  have hB' := abs_le.mp e₂
  have hE₁ : |tiltIncrement (1-α) L 1| ≤ E := by
    rw [hf]
    unfold E
    have hQ₁ := le_abs_self (β^2-α^2)
    have hQ₂ := neg_le_abs (β^2-α^2)
    have hBy := mul_nonneg hβ hy
    exact abs_le.mpr ⟨by nlinarith only [hB.1,hB.2,hB'.1,hB'.2,hQ₂,hyU,hBy,sq_nonneg y],
      by nlinarith only [hB.1,hB.2,hB'.1,hB'.2,hQ₁,hyL]⟩
  have hS := tilt_endpoint_sum b hr hK hKm hg hgN hα (by linarith only [hα'])
    hβ (by linarith only [hden])
  change tiltIncrement (1-α) L 1+tiltIncrement (1+β) (-L) 1 =
    y*((1+β)-(1-α)/(1+y)) at hS
  have hSum : y*((1+β)-(1-α)/(1+y)) ≤ y*(α+β+y) := by
    apply mul_le_mul_of_nonneg_left _ hy
    have hh : 1-α-y ≤ (1-α)/(1+y) := by
      rw [le_div_iff₀ hy']
      nlinarith only [mul_nonneg hα hy,sq_nonneg y]
    linarith only [hh]
  refine ⟨hE₁,?_⟩
  change tiltIncrement (1+β) (-L) 1 ≤ E+y*(α+β+y)
  linarith only [hS,hSum,(abs_le.mp hE₁).1]

end Window.Recover
