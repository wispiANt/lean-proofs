module

public import Chord.PoissonExponential
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section

/-! Differentiate the Poisson exponential formula. The intensity
derivative is integrable because the jumps are at most one. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Chord

theorem hasDerivAt_poisson_exponent {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hS : ∀ᵐ w ∂ν, w ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ w, Real.exp (t*w)-1 ∂ν)
      (∫ w, w*Real.exp (s*w) ∂ν) s := by
  let F (t w : ℝ) := Real.exp (t*w)-1
  let D (t w : ℝ) := w*Real.exp (t*w)
  let g (w : ℝ) := Real.exp (|s|+1)*w
  have hFi : Integrable (F s) ν := exp_linear_defect_integrable hν hS s
  have hg : Integrable g ν := hν.const_mul _
  have hDm : AEStronglyMeasurable (D s) ν := by dsimp [D]; fun_prop
  have hFm : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) ν :=
    Eventually.of_forall fun t => by dsimp [F]; fun_prop
  have hB : ∀ᵐ w ∂ν, ∀ t ∈ Metric.ball s 1, ‖D t w‖ ≤ g w := by
    filter_upwards [hS] with w hw t ht
    have ht' : |t-s| < 1 := by simpa only [Metric.mem_ball,Real.dist_eq] using ht
    have ht'' : t ≤ |s|+1 := by
      have h₁ := (abs_lt.mp ht').2
      linarith only [h₁,le_abs_self s]
    have h₁ : t*w ≤ |s|+1 := (mul_le_mul_of_nonneg_right ht'' hw.1).trans
      (by simpa using mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ |s|+1 by positivity))
    change ‖w*Real.exp (t*w)‖ ≤ Real.exp (|s|+1)*w
    rw [Real.norm_of_nonneg (mul_nonneg hw.1 (Real.exp_pos _).le),mul_comm w]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₁) hw.1
  have hD : ∀ᵐ w ∂ν, ∀ t ∈ Metric.ball s 1, HasDerivAt (fun u => F u w) (D t w) t :=
    ae_of_all _ fun w t _ => by
      have h := (((hasDerivAt_id t).mul_const w).exp).sub_const 1
      simpa only [F,D,id_eq,one_mul,mul_one,mul_comm] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
    hFm hFi hDm hB hg hD).2

theorem poissonSum_exponential_weighted {P ν : Measure ℝ} [IsProbabilityMeasure P] {c : ℝ}
    (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hS : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id) (s : ℝ) :
    (∫ x, x*Real.exp (s*x) ∂P) =
      (c*∫ w, w*Real.exp (s*w) ∂ν)*(∫ x, Real.exp (s*x) ∂P) := by
  have hInt : integrableExpSet id P = univ := by
    apply Set.eq_univ_of_forall
    intro t
    exact (poissonSum_exponential hc hν hS hP t).1
  have hD := hasDerivAt_mgf (X := id) (μ := P) (t := s) (by simp [hInt])
  have he : mgf id P = fun t => Real.exp (c*∫ w, Real.exp (t*w)-1 ∂ν) :=
    funext fun t => (poissonSum_exponential hc hν hS hP t).2
  rw [he] at hD
  have hD' := ((hasDerivAt_poisson_exponent hν (hS.mono fun _ h => ⟨h.1.le,h.2⟩) s).const_mul c).exp
  rw [(poissonSum_exponential hc hν hS hP s).2,mul_comm]
  exact hD.unique hD'

theorem poissonSum_mean {P ν : Measure ℝ} [IsProbabilityMeasure P] {c : ℝ}
    (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hS : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id) :
    (∫ x, x ∂P) = c*∫ w, w ∂ν := by
  simpa using poissonSum_exponential_weighted hc hν hS hP 0

end Chord
