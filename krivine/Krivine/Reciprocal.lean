module
public import Krivine.Radius

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries Filter Topology Metric

def quotient (G : ℂ → ℂ) (z : ℂ) : ℂ := (dslope G 0 z)⁻¹

structure Good (G : ℂ → ℂ) : Prop where
  zero : G 0 = 0
  one : deriv G 0 = 1
  regular : ∀ z, ‖z‖ < Real.pi/2 → AnalyticAt ℂ G z
  nonzero : ∀ z, ‖z‖ < Real.pi/2 → z ≠ 0 → G z ≠ 0

namespace Good
variable {G : ℂ → ℂ} (h : Good G)
include h

theorem q_zero : quotient G 0 = 1 := by
  rw [quotient, dslope_same, h.one, inv_one]

theorem q_eq {z : ℂ} (hz : z ≠ 0) : quotient G z = z * (G z)⁻¹ := by
  simp [quotient, dslope_of_ne _ hz, slope_def_field, h.zero, div_eq_mul_inv]

theorem q_analytic {z : ℂ} (hz : ‖z‖ < Real.pi/2) : AnalyticAt ℂ (quotient G) z := by
  refine ((h.regular z hz).dslope 0).inv ?_
  by_cases he : z = 0
  · rw [he, dslope_same, h.one]; exact one_ne_zero
  rw [dslope_of_ne _ he, slope_def_field, h.zero, sub_zero, sub_zero]
  exact div_ne_zero (h.nonzero _ hz he) he

theorem q_jet : jet G * jet (quotient G) = X := by
  have ho : ‖(0:ℂ)‖ < Real.pi/2 := by simp [Real.pi_pos]
  rw [← jet_mul (h.regular 0 ho) (h.q_analytic ho), ← jet_id]
  apply jet_congr
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (half_pos Real.pi_pos)] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Pi.mul_apply]
  by_cases he : z = 0
  · rw [he,h.zero,zero_mul]
  rw [h.q_eq he, mul_left_comm, mul_inv_cancel₀ (h.nonzero z hz he), mul_one]

theorem q_coeff : coeff 0 (jet (quotient G)) ≠ 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, jet_zero, h.q_zero]
  exact one_ne_zero

theorem analytic_circle (n : ℕ) {r : ℝ} (hr : r < Real.pi/2) :
    DiffContOnCl ℂ (Complex.cos * quotient G ^ n) (ball 0 r) := by
  apply DifferentiableOn.diffContOnCl_ball (U := ball (0:ℂ) (Real.pi/2))
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (Complex.analyticAt_cos.mul ((h.q_analytic hz).pow n)).differentiableAt.differentiableWithinAt
  exact closedBall_subset_ball hr

theorem linear : coeff 1 (jet G) = 1 := by
  have he := congrArg (coeff 0) (jet_deriv G)
  rw [coeff_derivative, coeff_zero_eq_constantCoeff_apply, jet_zero, h.one] at he
  simpa using he

end Good
end Krivine
