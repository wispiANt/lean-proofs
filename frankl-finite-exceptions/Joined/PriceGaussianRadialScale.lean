module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Joined.PriceGaussianProductDensity

@[expose] public section

/-! How the radial exponential moment changes under uniform dilation. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

def priceRadialIntegral (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (priceProductNorm x*Real.exp (-(priceProductNorm x)^2/2))

theorem price_radial_integral_scale (n : ℕ) (s : ℝ) (hs : 0 < s) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal
      (priceProductNorm x*Real.exp (-(priceProductNorm x/s)^2/2))) =
      ENNReal.ofReal (s^(n+1))*priceRadialIntegral n := by
  let F (x : Fin n → ℝ) := ENNReal.ofReal (priceProductNorm x*Real.exp (-(priceProductNorm x/s)^2/2))
  let G (x : Fin n → ℝ) := ENNReal.ofReal (priceProductNorm x*Real.exp (-(priceProductNorm x)^2/2))
  let h (x : Fin n → ℝ) := s • x
  have hn := price_productNorm_measurable n
  have hF : Measurable F := (hn.mul (((hn.div_const s).pow_const 2).neg.div_const 2).exp).ennreal_ofReal
  have hh : Measurable h := by unfold h; fun_prop
  have hH : (volume : Measure (Fin n → ℝ)).map h = ENNReal.ofReal ((s^n)⁻¹) • volume := by
    have hM := Measure.map_addHaar_smul (volume : Measure (Fin n → ℝ)) hs.ne'
    change (volume : Measure (Fin n → ℝ)).map h = _
    simpa only [h,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,abs_of_nonneg (by positivity : 0 ≤ (s^n)⁻¹)] using hM
  have hFG (x : Fin n → ℝ) : F (h x) = ENNReal.ofReal s*G x := by
    unfold F h G
    rw [price_productNorm_smul,abs_of_pos hs,mul_div_cancel_left₀ _ hs.ne',
      mul_assoc,ENNReal.ofReal_mul hs.le]
  have he := lintegral_map (μ := (volume : Measure (Fin n → ℝ))) hF hh
  rw [hH,lintegral_smul_measure] at he
  simp_rw [hFG] at he
  have hG : Measurable G := (hn.mul ((hn.pow_const 2).neg.div_const 2).exp).ennreal_ofReal
  rw [lintegral_const_mul _ hG] at he
  change ENNReal.ofReal ((s^n)⁻¹) * (∫⁻ x, F x) =
    ENNReal.ofReal s * priceRadialIntegral n at he
  have hx : ENNReal.ofReal (s^n)*ENNReal.ofReal ((s^n)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ s^n),mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),
      ENNReal.ofReal_one]
  have h := congrArg (fun x => ENNReal.ofReal (s^n)*x) he
  simp only [← mul_assoc,hx,one_mul,← ENNReal.ofReal_mul (by positivity : 0 ≤ s^n),← pow_succ] at h
  exact h

theorem price_radial_integral_lt_top (n : ℕ) : priceRadialIntegral n < ∞ := by
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hM := map_pi_eq_stdGaussian (ι := Fin n)
  have hI : Integrable (priceProductNorm : (Fin n → ℝ) → ℝ) μ := by
    have hm : Integrable (fun x : Vec n => ‖x‖) (stdGaussian (Vec n)) :=
      (IsGaussian.integrable_id (μ := stdGaussian (Vec n))).norm
    rw [← hM,integrable_map_measure (by fun_prop) (by fun_prop)] at hm
    convert hm using 1
    funext x
    change priceProductNorm x = ‖WithLp.toLp 2 x‖
    rw [EuclideanSpace.norm_eq]
    simp only [priceProductNorm,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]
  have hμ := price_standard_product_density n
  change μ = _ at hμ
  rw [hμ] at hI
  have hD : Measurable (fun x : Fin n → ℝ =>
      ENNReal.ofReal (priceGaussianFactor^n * Real.exp (-(priceProductNorm x)^2/2))) :=
    ((((price_productNorm_measurable n).pow_const 2).neg.div_const 2).exp.const_mul _).ennreal_ofReal
  have hi := (integrable_withDensity_iff_integrable_smul' hD
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hI
  have hC : 0 < priceGaussianFactor^n := pow_pos (by unfold priceGaussianFactor; positivity) _
  have he (x : Fin n → ℝ) :
      (ENNReal.ofReal (priceGaussianFactor^n * Real.exp (-(priceProductNorm x)^2/2))).toReal •
      priceProductNorm x = priceGaussianFactor^n*(priceProductNorm x*Real.exp (-(priceProductNorm x)^2/2)) := by
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.exp_nonneg _)),smul_eq_mul]
    ring
  simp_rw [he] at hi
  have hi' : Integrable (fun x : Fin n → ℝ => priceProductNorm x*Real.exp (-(priceProductNorm x)^2/2)) := by
    convert hi.const_mul (priceGaussianFactor^n)⁻¹ using 1
    funext x
    simp only [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]
  unfold priceRadialIntegral
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => mul_nonneg
    (Real.sqrt_nonneg _) (Real.exp_nonneg _))]
  exact ENNReal.ofReal_lt_top

end Diffuse
