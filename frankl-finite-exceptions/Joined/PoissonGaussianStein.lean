module

public import Joined.PoissonGaussianPart

@[expose] public section

/-! The Gaussian term in the indicator Stein identity for arbitrary
positive variance. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace Diffuse

set_option maxHeartbeats 900000 in
theorem gaussian_truncated_first_moment (α : ℝ≥0) (hα : α ≠ 0) (b : ℝ) :
    (∫ x in Iic b, x ∂gaussianReal 0 α) = -(α:ℝ)*gaussianPDFReal 0 α b := by
  let γ := gaussianReal 0 α
  let f (x : ℝ) := x*gaussianPDFReal 0 α x
  have hα' : (0:ℝ) < α := by exact_mod_cast (pos_iff_ne_zero.mpr hα)
  have hpdf (x : ℝ) : (gaussianPDF 0 α x).toReal = gaussianPDFReal 0 α x := by
    rw [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  have hi : Integrable (fun x : ℝ => x) γ := memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hfi : Integrable f := by
    rw [show γ = volume.withDensity (gaussianPDF 0 α) from gaussianReal_of_var_ne_zero _ hα] at hi
    have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
       (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
    simpa only [f,hpdf,smul_eq_mul,mul_comm] using h
  have he : (∫ x in Iic b, x ∂γ) = ∫ x in Iic b, f x := by
    rw [show γ = volume.withDensity (gaussianPDF 0 α) from gaussianReal_of_var_ne_zero _ hα,
      setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        (measurable_gaussianPDF _ _).aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
        (fun x => x) measurableSet_Iic]
    simp only [f,hpdf,smul_eq_mul,mul_comm]
  let D (x : ℝ) := -(α:ℝ)*gaussianPDFReal 0 α x
  have hP (x : ℝ) : gaussianPDFReal 0 α x = (Real.sqrt (2*Real.pi*α))⁻¹*Real.exp (-(x^2/(2*(α:ℝ)))) := by
    simp only [gaussianPDFReal_def,sub_zero,neg_div]
  have hD (x : ℝ) : HasDerivAt D (f x) x := by
    have h₁ := ((hasDerivAt_pow 2 x).div_const (2*(α:ℝ))).neg
    have h := h₁.exp.const_mul (-(α:ℝ)*(Real.sqrt (2*Real.pi*α))⁻¹)
    have ha : D = fun y => (-(α:ℝ)*(Real.sqrt (2*Real.pi*α))⁻¹)*Real.exp (-(y^2/(2*(α:ℝ)))) := by
      funext y
      rw [show D y = -(α:ℝ)*gaussianPDFReal 0 α y from rfl,hP]
      ring
    rw [ha]
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply, Nat.cast_ofNat, show (2:ℕ)-1 = 1 by decide,pow_one]
    unfold f
    rw [hP]
    field_simp [hα'.ne']
  have hPow : Tendsto (fun x : ℝ => x^2) atBot atTop := by
    have h := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_neg_atBot_atTop (G := ℝ))
    convert h using 1
    funext z
    exact (neg_sq z).symm
  have hT := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hPow.atTop_div_const (by positivity : 0 < 2*(α:ℝ)))).const_mul
      (-(α:ℝ)*(Real.sqrt (2*Real.pi*α))⁻¹)
  have hlim : Tendsto D atBot (𝓝 0) := by
    simp_rw [D,hP,← mul_assoc]
    simpa only [Function.comp_apply,mul_zero] using hT
  rw [he,integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hD x) hfi.integrableOn hlim,sub_zero]

end Diffuse
