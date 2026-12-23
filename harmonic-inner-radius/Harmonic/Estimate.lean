module

public import Harmonic.Family
public import Harmonic.Schwarz
public import Harmonic.Frontier
public import Harmonic.Bounds
public import PaperLib.Analysis.HarmonicMapping.Schwarzian

@[expose] public section

open Metric Set Complex
open scoped ComplexConjugate
noncomputable section
namespace Harmonic



theorem weighted_bound {S : ℂ → ℂ} {L r : ℝ} (hr : r < 1)
    (hs : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖^2)^2 * ‖S z‖ ≤ L)
    (z : ℂ) (hz : ‖z‖ ≤ r) : ‖S z‖ ≤ L / (1 - r^2)^2 := by
  have hr' : 0 < 1-r^2 := by nlinarith [norm_nonneg z]
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (hs z (by simpa using hz.trans_lt hr))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr'.le
    (by nlinarith [norm_nonneg z]) 2) (norm_nonneg _)

/-- Variable-radius estimate at a zero of the dilatation. -/
theorem frontier_estimate {h g : ℂ → ℂ} {r ρ L : ℝ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hd : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0)
    (hw : ∀ z ∈ ball (0 : ℂ) 1, ‖dil h g z‖ < 1)
    (hw0 : dil h g 0 = 0)
    (hl : 0 ≤ L)
    (hs : harmonicSchwarzianNorm (mapping h g) (ball 0 1) ≤ ENNReal.ofReal L)
    (hr : 0 < r) (hr1 : r < 1) (hp : 0 < ρ) (hp1 : ρ < 1)
    (hout : ∀ z : ℂ, ‖z‖ = r → ρ ≤ ‖dil h g z‖) :
    3/2 * ‖deriv (dil h g) 0‖^2 * ρ^2 * (1-r^2)^2 / (1-ρ^2)^2 ≤ L := by
  let w := dil h g
  let b := fun z => logDeriv (deriv h) z * deriv w z - iteratedDeriv 2 w z
  let c := fun z => (3/2 : ℂ) * deriv w z ^ 2
  have hi : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have wa : AnalyticOnNhd ℂ w (closedBall 0 r) := fun z hz =>
    (hg z (hi hz)).deriv.div (hh z (hi hz)).deriv (hd z (hi hz))
  have ha : DifferentiableOn ℂ (TauCeti.schwarzian h) (closedBall 0 r) := by
    intro z hz
    have a := (hh z (hi hz)).deriv
    have d := hd z (hi hz)
    change DifferentiableWithinAt ℂ (fun x => TauCeti.schwarzian h x) _ z
    simp only [TauCeti.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_zero]
    exact (((analyticAt_const.mul a.deriv.deriv).mul a).sub
      (analyticAt_const.mul (a.deriv.pow 2)) |>.div (analyticAt_const.mul (a.pow 2))
      (by simp [d])).differentiableAt.differentiableWithinAt
  have hb : DifferentiableOn ℂ b (closedBall 0 r) := by
    intro z hz
    have a := (hh z (hi hz)).deriv
    have v := (wa z hz).deriv
    simp only [b, logDeriv_apply, iteratedDeriv_succ, iteratedDeriv_zero]
    exact (((a.deriv.div a (hd z (hi hz))).mul v).sub v.deriv).differentiableAt.differentiableWithinAt
  have hc : DifferentiableOn ℂ c (closedBall 0 r) := fun z hz =>
    ((wa z hz).deriv.differentiableAt.pow 2).const_mul _ |>.differentiableWithinAt
  have hi' : ∀ z : ℂ, ‖z‖ ≤ r → z ∈ ball (0 : ℂ) 1 :=
    fun z hz => by simpa using hz.trans_lt hr1
  have H := level_quadratic hr hp (fun z hz => (wa z hz).differentiableAt.differentiableWithinAt)
    hw0 ha hb hc hout (S := harmonicSchwarzian (mapping h g)) (by
      intro z hz
      have hZ := hi' z hz
      rw [harmonicSchwarzian_add_conj_eq (h := h) (g := g) (by rfl)
        (hh z hZ) (hg z hZ) (hd z hZ) (hw z hZ)]
      unfold b c w dil
      ring) (weighted_bound hr1 ((harmonicSchwarzianNorm_ball_le_iff hl).mp hs))
  apply cancel_level hp hp1 (by nlinarith : 0 < 1-r^2)
  have he : ‖1 - (ρ : ℂ)^2‖ = 1-ρ^2 := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_pos (by nlinarith)]
  simpa [c, w, norm_div, norm_pow, he, abs_of_pos hp] using H

/-- Finite quartic estimate for a map normalized at a point maximizing
the hyperbolic derivative of the dilatation. -/
theorem normalized_quartic {h g : ℂ → ℂ} {M L : ℝ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hd : ∀ z ∈ ball (0 : ℂ) 1, deriv h z ≠ 0)
    (hw : ∀ z ∈ ball (0 : ℂ) 1, ‖dil h g z‖ < 1)
    (hw0 : dil h g 0 = 0) (hp : ‖deriv (dil h g) 0‖ = M)
    (hm : 0 ≤ M)
    (hmax : ∀ z ∈ ball (0 : ℂ) 1,
      (1-‖z‖^2)*‖deriv (dil h g) z‖ / (1-‖dil h g z‖^2) ≤ M)
    (hl : 0 ≤ L)
    (hs : harmonicSchwarzianNorm (mapping h g) (ball 0 1) ≤ ENNReal.ofReal L) :
    1323/12800 * M^4 ≤ L := by
  rcases hm.eq_or_lt with H | H
  · simpa [← H] using hl
  have wa : AnalyticOnNhd ℂ (dil h g) (ball 0 1) := fun z hz =>
    (hg z hz).deriv.div (hh z hz).deriv (hd z hz)
  have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      (1-‖z‖^2)*‖deriv (dil h g) z‖ ≤ M := by
    have hpos : 0 < 1-‖dil h g z‖^2 := by nlinarith [hw z hz, norm_nonneg (dil h g z)]
    exact ((div_le_iff₀ hpos).mp (hmax z hz)).trans
      (by nlinarith [mul_nonneg hm (sq_nonneg ‖dil h g z‖)])
  have hout := half_circle_norm wa hw0 H hp hb
  have hhf : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
  have hρ := (hout _ hhf).trans_lt (hw _ (by rw [mem_ball, dist_zero_right, hhf]; norm_num))
  apply quartic hρ hm
  simpa [hp] using frontier_estimate hh hg hd hw hw0 hl hs
    (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by positivity) hρ hout

end Harmonic
