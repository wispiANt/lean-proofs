module

public import Joined.PriceSphereCoordinateLaw

@[expose] public section

/-! Bounded projection density of the uniform sphere law. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

def priceCosineKernel (r t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (priceCosineJacobian r t)*gaussianPDF 0 1 (priceCosineInverse r t)

theorem price_cosineKernel_measurable : Measurable (fun z : ℝ × ℝ => priceCosineKernel z.1 z.2) := by
  unfold priceCosineKernel priceCosineJacobian priceCosineInverse
  have h₁ : Measurable (fun z : ℝ × ℝ => z.1/(Real.sqrt (1-z.2^2))^3) := by fun_prop
  have h₂ : Measurable (fun z : ℝ × ℝ => z.1*z.2/Real.sqrt (1-z.2^2)) := by fun_prop
  exact h₁.ennreal_ofReal.mul ((measurable_gaussianPDF _ _).comp h₂)

private theorem price_kernel_radial_product (n : ℕ) (t R : ℝ) (hR : 0 ≤ R)
    (ht : t ∈ Ioo (-1:ℝ) 1) :
    let D := Real.sqrt (1-t^2)
    let C := priceGaussianFactor
    ENNReal.ofReal (C^n*Real.exp (-(R^2)/2))*priceCosineKernel R t =
      ENNReal.ofReal (C^(n+1)/D^3)*ENNReal.ofReal (R*Real.exp (-(R/D)^2/2)) := by
  intro D C
  have hS : 0 < 1-t^2 := by
    have h := mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith only [ht.1])
    nlinarith only [h]
  have hD : 0 < D := Real.sqrt_pos.mpr hS
  have hD₂ : D^2 = 1-t^2 := Real.sq_sqrt hS.le
  have hC : 0 ≤ C := by unfold C priceGaussianFactor; positivity
  let u := C^n*Real.exp (-(R^2)/2)
  let v := R/D^3
  let w := C*Real.exp (-((R*t/D)^2)/2)
  have huv : 0 ≤ u*v := mul_nonneg (mul_nonneg (pow_nonneg hC _) (Real.exp_nonneg _))
    (div_nonneg hR (by positivity))
  have hExp : -(R^2)/2+-((R*t/D)^2)/2 = -((R/D)^2)/2 := by
    field_simp [hD.ne']
    nlinarith only [congrArg (fun x : ℝ => R^2*x) hD₂]
  have hPdf : gaussianPDF 0 1 (priceCosineInverse R t) = ENNReal.ofReal w := by
    unfold w gaussianPDF gaussianPDFReal
    change ENNReal.ofReal ((Real.sqrt (2*Real.pi*(1:ℝ)))⁻¹ *
      Real.exp (-((R*t/D)-0)^2/(2*(1:ℝ)))) = _
    simp only [mul_one,sub_zero]
    rfl
  change ENNReal.ofReal u * (ENNReal.ofReal v * gaussianPDF 0 1 (priceCosineInverse R t)) = _
  rw [hPdf,← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC _) (Real.exp_nonneg _)),
    ← ENNReal.ofReal_mul huv,← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hC _) (by positivity : 0 ≤ D^3))]
  congr 1
  unfold u v w
  rw [show (C^n*Real.exp (-(R^2)/2))*(R/D^3)*(C*Real.exp (-((R*t/D)^2)/2)) =
    C^(n+1)/D^3*(R*(Real.exp (-(R^2)/2)*Real.exp (-((R*t/D)^2)/2))) by rw [pow_succ]; ring,
    ← Real.exp_add,hExp]

set_option maxHeartbeats 1200000 in
theorem price_cosine_kernel_integral (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
    (∫⁻ y : Fin n → ℝ, priceCosineKernel (priceProductNorm y) t
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
      ENNReal.ofReal (priceGaussianFactor^(n+1)*(Real.sqrt (1-t^2))^(n-2)) * priceRadialIntegral n := by
  let D := Real.sqrt (1-t^2)
  let C := priceGaussianFactor
  have hS : 0 < 1-t^2 := by
    have h := mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith only [ht.1])
    nlinarith only [h]
  have hD : 0 < D := Real.sqrt_pos.mpr hS
  have hC : 0 ≤ C := by unfold C priceGaussianFactor; positivity
  have hP : Measurable (fun y : Fin n → ℝ => (priceProductNorm y,t)) :=
    (price_productNorm_measurable n).prodMk measurable_const
  have hm : Measurable (fun y : Fin n → ℝ => priceCosineKernel (priceProductNorm y) t) := by
    change Measurable ((fun z : ℝ × ℝ => priceCosineKernel z.1 z.2) ∘
      (fun y : Fin n → ℝ => (priceProductNorm y,t)))
    exact Measurable.comp price_cosineKernel_measurable hP
  let F (y : Fin n → ℝ) := ENNReal.ofReal (C^n*Real.exp (-(priceProductNorm y)^2/2))
  let G (y : Fin n → ℝ) := priceCosineKernel (priceProductNorm y) t
  have hF : Measurable F := by
    change Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (C^n*Real.exp (-(priceProductNorm y)^2/2)))
    have h := price_productNorm_measurable n
    have hE : Measurable (fun y : Fin n → ℝ => Real.exp (-(priceProductNorm y)^2/2)) :=
      ((h.pow_const 2).neg.div_const 2).exp
    exact (hE.const_mul (C^n)).ennreal_ofReal
  have hh := lintegral_withDensity_eq_lintegral_mul (volume : Measure (Fin n → ℝ))
    (f := F) hF (g := G) hm
  rw [price_standard_product_density]
  change (∫⁻ y, G y ∂(volume : Measure (Fin n → ℝ)).withDensity F) = _
  rw [hh]
  have he (y : Fin n → ℝ) :
      ENNReal.ofReal (C^n*Real.exp (-(priceProductNorm y)^2/2)) *
        priceCosineKernel (priceProductNorm y) t =
      ENNReal.ofReal (C^(n+1)/D^3) *
        ENNReal.ofReal (priceProductNorm y*Real.exp (-(priceProductNorm y/D)^2/2))  :=
    price_kernel_radial_product n t (priceProductNorm y) (Real.sqrt_nonneg _) ht
  let J (y : Fin n → ℝ) :=
    ENNReal.ofReal (priceProductNorm y*Real.exp (-(priceProductNorm y/D)^2/2))
  have hJ : Measurable J := by
    have h := price_productNorm_measurable n
    exact (h.mul (((h.div_const D).pow_const 2).neg.div_const 2).exp).ennreal_ofReal
  have hI : (∫⁻ y, (F*G) y) = ∫⁻ y, ENNReal.ofReal (C^(n+1)/D^3)*J y :=
    lintegral_congr (fun y => he y)
  rw [hI,lintegral_const_mul _ hJ]
  change ENNReal.ofReal (C^(n+1)/D^3)*(∫⁻ y : Fin n → ℝ,
    ENNReal.ofReal (priceProductNorm y*Real.exp (-(priceProductNorm y/D)^2/2))) = _
  rw [price_radial_integral_scale n D hD,← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hC _) (by positivity : 0 ≤ D^3))]
  have hEq : C^(n+1)/D^3 * D^(n+1) = C^(n+1)*D^(n-2) := by
    have hn' : n+1 = n-2+3 := by omega
    conv_lhs => rw [show D^(n+1) = D^(n-2)*D^3 by rw [← pow_add,hn']]
    field_simp [hD.ne']
  rw [hEq]

set_option maxHeartbeats 900000 in
theorem priceSphereLaw_coordinate_density (n : ℕ) (hn : 2 ≤ n) (A : Set ℝ) (hA : MeasurableSet A) :
    ((priceSphereLaw (n+1)).map (fun x => x 0)) A =
      ∫⁻ t in A ∩ Ioo (-1:ℝ) 1,
        ENNReal.ofReal (priceGaussianFactor^(n+1)*(Real.sqrt (1-t^2))^(n-2))*
          priceRadialIntegral n := by
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let S := A ∩ Ioo (-1:ℝ) 1
  have hS := hA.inter (measurableSet_Ioo : MeasurableSet (Ioo (-1:ℝ) 1))
  rw [priceSphereLaw_coordinate_conditional n A hA]
  have he :
      (∫⁻ y, ((gaussianReal 0 1).map (priceDirectionCosine (priceProductNorm y))) A ∂μ) =
        ∫⁻ y : Fin n → ℝ, (∫⁻ t : ℝ in S, priceCosineKernel (priceProductNorm y) t) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [priceProductNorm_ae_pos n (by omega)] with y hy
    exact price_directionCosine_gaussian_apply _ hy A hA
  rw [he,lintegral_lintegral_swap (f := fun y t => priceCosineKernel (priceProductNorm y) t)
    (price_cosineKernel_measurable.comp
      (((price_productNorm_measurable n).comp measurable_fst).prodMk measurable_snd)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with t ht
  exact price_cosine_kernel_integral n hn t ht.2

end Diffuse
