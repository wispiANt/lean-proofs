module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

/-! The standard Gaussian measure has density `(2π)^(-d/2) exp(-|x|²/2)`. -/

open MeasureTheory ProbabilityTheory Real Module
open scoped RealInnerProductSpace ENNReal

namespace Diffuse.PriceNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian density. -/
noncomputable def dens (x : E) : ℝ :=
  (2 * π) ^ (-(finrank ℝ E : ℝ) / 2) * rexp (-(1 / 2) * ‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dens_pos (x : E) : 0 < dens x := by unfold dens; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_dens : Continuous (dens : E → ℝ) := by unfold dens; fun_prop

lemma integrable_exp_quad {b : ℝ} (hb : 0 < b) (w : E) :
    Integrable (fun v : E ↦ rexp (-b * ‖v‖ ^ 2 + ⟪w, v⟫)) := by
  have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (b : ℂ))
    (by simpa using hb) 1 w
  have h := h0.norm
  refine h.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  have e : (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + 1 * ((⟪w, v⟫ : ℝ) : ℂ))
      = ((-b * ‖v‖ ^ 2 + ⟪w, v⟫ : ℝ) : ℂ) := by push_cast; ring
  change ‖Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + 1 * ((⟪w, v⟫ : ℝ) : ℂ))‖ = _
  rw [e, Complex.norm_exp, Complex.ofReal_re]

lemma integral_dens : ∫ x : E, dens x = 1 := by
  unfold dens
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num),
    show π / (1 / 2) = 2 * π by ring, ← rpow_add (by positivity)]
  simp [neg_div]

lemma integrable_dens : Integrable (dens : E → ℝ) := by
  by_contra h
  have := integral_undef h
  rw [integral_dens] at this
  exact one_ne_zero this

lemma lintegral_dens : ∫⁻ x : E, ENNReal.ofReal (dens x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_dens
    (Filter.Eventually.of_forall fun x ↦ (dens_pos x).le), integral_dens, ENNReal.ofReal_one]

/-- The standard Gaussian measure through its density. -/
lemma stdGaussian_eq_withDensity :
    stdGaussian E = volume.withDensity (fun x ↦ ENNReal.ofReal (dens x)) := by
  have : IsProbabilityMeasure ((volume : Measure E).withDensity
      (fun x ↦ ENNReal.ofReal (dens x))) := ⟨by simp [lintegral_dens]⟩
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (by have := (continuous_dens (E := E)).measurable; fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / 2 : ℂ))
    (by norm_num) Complex.I t
  have e : ∀ x : E, (ENNReal.ofReal (dens x)).toReal • Complex.exp ((⟪x, t⟫ : ℝ) * Complex.I)
      = ((2 * π) ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) *
        Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + Complex.I * ((⟪t, x⟫ : ℝ) : ℂ)) := by
    intro x
    rw [ENNReal.toReal_ofReal (dens_pos x).le, Complex.exp_add, real_inner_comm, dens,
      Complex.real_smul]
    push_cast
    rw [mul_comm Complex.I]; ring
  simp_rw [e]
  rw [integral_const_mul, h]
  have c : (((2 * π) ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      (π / (1 / 2 : ℂ)) ^ ((finrank ℝ E : ℂ) / 2) = 1 := by
    have : (π / (1 / 2 : ℂ)) ^ ((finrank ℝ E : ℂ) / 2)
        = (((2 * π) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity)]
      push_cast
      congr 1
      ring
    rw [this, ← Complex.ofReal_mul, ← rpow_add (by positivity)]
    simp [neg_div]
  rw [← mul_assoc, c, one_mul]
  congr 1
  rw [Complex.I_sq]
  ring

lemma integral_stdGaussian (f : E → ℝ) :
    ∫ z, f z ∂(stdGaussian E) = ∫ z, f z * dens z := by
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (by have := (continuous_dens (E := E)).measurable; fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (dens_pos x).le, mul_comm]

/-- Averages over a moved and scaled Gaussian, as an integral against the kernel. -/
lemma integral_shift_scale (f : E → ℝ) (x : E) {s : ℝ} (hs : 0 < s) :
    ∫ z, f (x + √s • z) ∂(stdGaussian E) =
      (2 * π * s) ^ (-(finrank ℝ E : ℝ) / 2) *
        ∫ y, f y * rexp (-(1 / (2 * s)) * ‖y - x‖ ^ 2) := by
  have hq : 0 < √s := sqrt_pos.2 hs
  rw [integral_stdGaussian]
  have h1 := Measure.integral_comp_smul (volume : Measure E)
    (fun y ↦ f (x + y) * dens ((√s)⁻¹ • y)) (√s)
  simp only [smul_smul, inv_mul_cancel₀ hq.ne', one_smul] at h1
  rw [h1]
  have h2 := integral_add_left_eq_self (μ := (volume : Measure E))
    (fun y ↦ f y * dens ((√s)⁻¹ • (y - x))) x
  simp only [add_sub_cancel_left] at h2
  rw [h2, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have h3 : |((√s) ^ finrank ℝ E)⁻¹| = s ^ (-(finrank ℝ E : ℝ) / 2) := by
    rw [abs_of_pos (by positivity), sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hs.le,
      ← rpow_neg hs.le]
    congr 1; ring
  have h4 : -(1 / 2) * ‖(√s)⁻¹ • (y - x)‖ ^ 2 = -(1 / (2 * s)) * ‖y - x‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_inv, inv_pow, norm_eq_abs, sq_abs, sq_sqrt hs.le]
    field_simp
  simp only [dens, h3, h4]
  rw [mul_rpow (by positivity) hs.le]
  ring

end Diffuse.PriceNoise
