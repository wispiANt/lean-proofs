module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Joined.PoissonComplexExponent

@[expose] public section

/-! The large-variance regime of the maximizing-sequence argument (§5.1). -/

open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal Topology

noncomputable section

namespace Diffuse

local instance : IsFiniteMeasure poissonKernelBase := poissonKernelBase_finite

private theorem kernelBase_mass : poissonKernelBase univ = ENNReal.ofReal (1/2) := by
  unfold poissonKernelBase
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : IntegrableOn (fun y : ℝ => 1-y) (Ioc 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    exact (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hn : ∀ᵐ y : ℝ ∂volume.restrict (Ioc 0 1), 0 ≤ 1-y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact sub_nonneg.mpr hy.2
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le (by norm_num)]
  congr 1
  change (∫ x : ℝ in (0 : ℝ)..1, (fun _ : ℝ => 1) x - id x) = _
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const]
  change (1-0)*1 - (∫ y in (0 : ℝ)..1, y) = _
  rw [integral_id]
  norm_num

private theorem kernelMeasure_mass (κ : Measure ℝ) [IsFiniteMeasure κ] :
    (poissonKernelMeasure κ).real univ = κ.real univ / 2 := by
  unfold poissonKernelMeasure
  rw [measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, kernelBase_mass, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)]
  ring

private theorem kernelMeasure_support (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ w ∂poissonKernelMeasure κ, |w| ≤ 1 := by
  rw [poissonKernelMeasure, ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  apply kernelProduct_support κ hκ

private theorem kernel_complex_error (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) (u : ℝ) :
    ‖complexMGF id (poissonKernelMeasure κ) ((u : ℂ)*I) -
      ((κ.real univ / 2 : ℝ) : ℂ)‖ ≤ |u| * (κ.real univ/2) := by
  let ρ := poissonKernelMeasure κ
  have hρ : IsFiniteMeasure ρ := by
    unfold ρ poissonKernelMeasure
    infer_instance
  have h1 : Integrable (fun w : ℝ => Complex.exp ((u : ℂ)*I*w)) ρ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun w => ?_)
    rw [Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have heq : (∫ w : ℝ, (1 : ℂ) ∂ρ) = ((κ.real univ/2 : ℝ) : ℂ) := by
    rw [integral_const]
    change ((ρ.real univ : ℝ) : ℂ) * 1 = _
    rw [mul_one, kernelMeasure_mass]
  change ‖(∫ w : ℝ, Complex.exp ((u : ℂ)*I*w) ∂ρ) - _‖ ≤ _
  rw [← heq, ← integral_sub h1 (integrable_const (1 : ℂ))]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← kernelMeasure_mass κ, ← show (∫ _w : ℝ, |u| ∂ρ) = |u| * ρ.real univ by
    rw [integral_const, smul_eq_mul, mul_comm]]
  refine integral_mono_ae (h1.sub (integrable_const _)).norm (integrable_const _) ?_
  filter_upwards [kernelMeasure_support κ hκ] with w hw
  rw [show (u : ℂ)*I*w = I*((u*w : ℝ) : ℂ) by push_cast; ring]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u*w)).trans
    (by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hw)

theorem poisson_scaled_exponent_error (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) (t : ℝ) (hV : 0 < κ.real univ) :
    let V := κ.real univ
    let z : ℂ := ((t / Real.sqrt V : ℝ) : ℂ) * I
    ‖z^2 * complexMGF id (poissonKernelMeasure κ) z + ((t^2/2 : ℝ) : ℂ)‖ ≤
      |t|^3 / (2*Real.sqrt V) := by
  intro V z
  let q := Real.sqrt V
  have hq : 0 < q := Real.sqrt_pos.mpr hV
  have hq₂ : q^2 = V := Real.sq_sqrt hV.le
  have hz : z^2 = -(((t^2/V : ℝ) : ℂ)) := by
    dsimp [z]
    rw [mul_pow, I_sq, mul_neg_one, ← ofReal_pow, div_pow, Real.sq_sqrt hV.le]
  have he : z^2 * ((V/2 : ℝ) : ℂ) = -((t^2/2 : ℝ) : ℂ) := by
    rw [hz, ← ofReal_neg, ← ofReal_mul, ← ofReal_neg]
    congr 1
    field_simp [show V ≠ 0 from hV.ne']
  rw [← sub_neg_eq_add, ← he, ← mul_sub, norm_mul, hz, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by exact div_nonneg (sq_nonneg t) hV.le)]
  have h := mul_le_mul_of_nonneg_left (kernel_complex_error κ hκ (t/q))
    (div_nonneg (sq_nonneg t) hV.le)
  refine h.trans_eq ?_
  rw [abs_div, abs_of_nonneg hq.le, ← sq_abs t]
  change |t|^2 / V * (|t| / q * (V/2)) = |t|^3 / (2*q)
  field_simp [show V ≠ 0 from hV.ne', hq.ne']

/-- The real jump law has mean zero and second moment equal to its
total squared-jump mass. -/
theorem poisson_jump_mean_second (κ μ : Measure ℝ) [IsFiniteMeasure κ] [IsProbabilityMeasure μ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) (hμ : IsJumpLaw κ μ) :
    (∫ z, z ∂μ) = 0 ∧ (∫ z, z^2 ∂μ) = κ.real univ := by
  let ρ := poissonKernelMeasure κ
  let m := mgf id ρ
  have hm₀ : m 0 = κ.real univ/2 := by
    dsimp [m]
    rw [mgf_zero', kernelMeasure_mass]
  have hρd (t : ℝ) : DifferentiableAt ℝ m t := by
    apply differentiableAt_mgf
    simp [ρ, poissonKernel_integrableExpSet κ hκ]
  have hρdd : DifferentiableAt ℝ (deriv m) 0 := by
    have ha : (0:ℝ) ∈ interior (integrableExpSet id ρ) := by
      simp [ρ, poissonKernel_integrableExpSet κ hκ]
    rw [← iteratedDeriv_one]
    exact differentiableAt_iteratedDeriv_mgf ha 1
  have hμi : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    have he : integrableExpSet id μ = univ := by
      ext t
      exact iff_true_intro (hμ t).1
    simp [he]
  have hcgf : cgf id μ = fun t => t^2*m t := by
    funext t
    have h : mgf id μ t = Real.exp (poissonExponent κ t) := (hμ t).2
    rw [cgf, h, Real.log_exp, poissonKernel_mgf κ hκ]
  have hderiv : deriv (cgf id μ) = fun t => 2*t*m t+t^2*deriv m t := by
    funext t
    rw [hcgf]
    have h := (hasDerivAt_pow 2 t).mul (hρd t).hasDerivAt
    have hd : deriv (fun t => t^2 * m t) t = _ := h.deriv
    simpa using hd
  have hzero : deriv (cgf id μ) 0 = 0 := by rw [hderiv]; ring
  have hmean : (∫ z, z ∂μ) = 0 := by
    simpa [deriv_cgf_zero hμi, measureReal_def] using hzero
  refine ⟨hmean, ?_⟩
  have hvar : iteratedDeriv 2 (cgf id μ) 0 = κ.real univ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    have hp := (hasDerivAt_id (0 : ℝ)).const_mul 2
    have h := (hp.mul (hρd 0).hasDerivAt).add ((hasDerivAt_pow 2 (0 : ℝ)).mul hρdd.hasDerivAt)
    have hd : deriv (fun t => 2*t*m t+t^2*deriv m t) 0 = _ := h.deriv
    have hh : deriv (fun t => 2*t*m t+t^2*deriv m t) 0 = 2*(κ.real univ/2) := by
      simpa [hm₀] using hd
    linarith
  rw [iteratedDeriv_two_cgf hμi, hzero, mgf_zero] at hvar
  simpa using hvar

/-- Diverging squared-jump mass forces the standardized jump law to
converge weakly to a standard Gaussian. -/
theorem poisson_jump_normal_limit (κ μ : ℕ → Measure ℝ)
    [∀ i, IsFiniteMeasure (κ i)] [∀ i, IsProbabilityMeasure (μ i)]
    (hκ : ∀ i, κ i (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hμ : ∀ i, IsJumpLaw (κ i) (μ i))
    (hV : Tendsto (fun i => (κ i).real univ) atTop atTop) :
    let P (i : ℕ) : ProbabilityMeasure ℝ :=
      ⟨(μ i).map (fun x => x / Real.sqrt ((κ i).real univ)),
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩
    let Γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
    Tendsto P atTop (𝓝 Γ) := by
  intro P Γ
  apply (ProbabilityMeasure.tendsto_iff_tendsto_charFun (μ := P) (μ₀ := Γ)).mpr
  intro t
  let V (i : ℕ) := (κ i).real univ
  let z (i : ℕ) : ℂ := ((t / Real.sqrt (V i) : ℝ) : ℂ) * I
  let Z (i : ℕ) := (z i)^2 * complexMGF id (poissonKernelMeasure (κ i)) (z i)
  have hpos : ∀ᶠ i : ℕ in atTop, 0 < V i := hV.eventually (eventually_gt_atTop 0)
  have hsqrt : Tendsto (fun i => (Real.sqrt (V i))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hV)
  have hr : Tendsto (fun i => |t|^3 / (2*Real.sqrt (V i))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := |t|^3/2)).mul hsqrt using 1
    · funext i
      ring
    · ring
  have hdiff : Tendsto Z atTop (𝓝 (-((t^2/2 : ℝ) : ℂ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hr
    filter_upwards [hpos] with i hi
    rw [sub_neg_eq_add]
    exact poisson_scaled_exponent_error (κ i) (hκ i) t hi
  have he (i : ℕ) : charFun ((P i : ProbabilityMeasure ℝ) : Measure ℝ) t = Complex.exp (Z i) := by
    change charFun ((μ i).map (fun x => x/Real.sqrt (V i))) t = _
    rw [← complexMGF_mul_I (by fun_prop)]
    have heq : complexMGF (fun x : ℝ => x/Real.sqrt (V i)) (μ i) ((t : ℂ)*I) =
        complexMGF id (μ i) (z i) := by
      unfold complexMGF
      apply integral_congr_ae
      filter_upwards with x
      dsimp [z]
      push_cast
      congr 1
      ring
    rw [heq, poisson_complex_mgf (κ i) (μ i) (hκ i) (hμ i)]
  simp_rw [he]
  have he₀ : charFun (gaussianReal 0 1) t = Complex.exp (-((t^2/2 : ℝ) : ℂ)) := by
    rw [charFun_gaussianReal]
    push_cast
    simp
  change Tendsto (fun i => Complex.exp (Z i)) atTop (𝓝 (charFun (gaussianReal 0 1) t))
  rw [he₀]
  exact Complex.continuous_exp.continuousAt.tendsto.comp hdiff

end Diffuse
