module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Joined.BridgeDirections

@[expose] public section

/-! First moments of Gaussian half-spaces (§6.2, Step 2). -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Diffuse

private theorem gaussianPDFReal_standard (x : ℝ) :
    gaussianPDFReal 0 1 x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal_def, mul_comm]

/-- A standard Gaussian truncated above (b) has first moment (-phi(b)). -/
theorem gaussianReal_truncated_first_moment (b : ℝ) :
    (∫ x in Iic b, x ∂gaussianReal 0 1) = -gaussianPDFReal 0 1 b := by
  let c := 1 / Real.sqrt (2 * Real.pi)
  let P (x : ℝ) := -c * Real.exp (-(x ^ 2) / 2)
  have hPDF : ∀ x, (gaussianPDF 0 1 x).toReal = gaussianPDFReal 0 1 x := fun x => by
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
  have hI : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := IsGaussian.integrable_id
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hI ⊢
  have hi : Integrable (fun x : ℝ => (gaussianPDF 0 1 x).toReal * x) volume :=
    (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hI
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (measurable_gaussianPDF _ _).aemeasurable (ae_of_all _ fun x => ENNReal.ofReal_lt_top)
    (fun x => x) measurableSet_Iic]
  simp_rw [smul_eq_mul]
  have hderiv (x : ℝ) : HasDerivAt P ((gaussianPDF 0 1 x).toReal * x) x := by
    have h := ((((hasDerivAt_id x).pow 2).neg).div_const 2).exp.const_mul (-c)
    convert h using 1
    · rfl
    · rw [hPDF, gaussianPDFReal_standard]
      dsimp [c, id]
      ring
  have hlim : Tendsto P atBot (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
      have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by decide : 2 ≠ 0)
      simpa only [Function.comp_def, Even.neg_pow (by decide : Even 2)] using
        hpow.comp (tendsto_neg_atBot_atTop (G := ℝ))
    have hd : Tendsto (fun x : ℝ => x ^ 2 / 2) atBot atTop :=
      hsq.atTop_div_const (by norm_num)
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hd).const_mul (-c)
    simpa [P, neg_div, Function.comp_def] using h
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hi.integrableOn hlim,
    sub_zero, gaussianPDFReal_standard]
  simp [P, c, neg_mul]

/-- The first moment of a Gaussian half-space is a multiple of its normal
vector. Reflection in the span of the normal fixes the half-space. -/
theorem stdGaussian_halfspace_first_moment {n : ℕ} (e : Vec n) (he : ‖e‖ = 1) (b : ℝ) :
    (∫ x in {x | inner ℝ e x ≤ b}, x ∂stdGaussian (Vec n)) = -gaussianPDFReal 0 1 b • e := by
  let γ := stdGaussian (Vec n)
  let L : StrongDual ℝ (Vec n) := innerSL ℝ e
  let E : Set (Vec n) := L ⁻¹' Iic b
  let K := Submodule.span ℝ ({e} : Set (Vec n))
  let R := K.reflection
  let m := ∫ x in E, x ∂γ
  have hE : MeasurableSet E := L.continuous.measurable measurableSet_Iic
  have hRx (x : Vec n) : L (R x) = L x := by
    change inner ℝ e (R x) = inner ℝ e x
    rw [show R x = (Submodule.span ℝ ({e} : Set (Vec n))).reflection x from rfl,
      Submodule.reflection_singleton_apply, inner_sub_right, two_smul, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    norm_num
  have hpre : R ⁻¹' E = E := by ext x; simp [E, hRx]
  have hmap : MeasurePreserving R γ γ := ⟨R.continuous.measurable, stdGaussian_map R⟩
  have hRmap : Measure.map R (γ.restrict E) = γ.restrict E := by
    ext A hA
    rw [Measure.map_apply hmap.measurable hA, Measure.restrict_apply (hmap.measurable hA),
      Measure.restrict_apply hA, ← hpre, ← preimage_inter, ← Measure.map_apply hmap.measurable
        (hA.inter hE), hmap.map_eq, hpre]
  have hm : R m = m := by
    let F := R.toContinuousLinearEquiv.toContinuousLinearMap
    have hI : IntegrableOn (fun x : Vec n => x) E γ :=
      (IsGaussian.integrable_id (μ := γ)).integrableOn
    change F (∫ x in E, x ∂γ) = ∫ x in E, x ∂γ
    rw [← F.integral_comp_comm hI]
    have hmapInt := integral_map (μ := γ.restrict E) (f := id)
      hmap.measurable.aemeasurable (by fun_prop : AEStronglyMeasurable id _)
    rw [hRmap] at hmapInt
    exact hmapInt.symm
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp ((Submodule.reflection_eq_self_iff m).mp hm)
  change m = -gaussianPDFReal 0 1 b • e
  have hLm : inner ℝ e m = -gaussianPDFReal 0 1 b := by
    have hI : IntegrableOn (fun x : Vec n => x) E γ :=
      (IsGaussian.integrable_id (μ := γ)).integrableOn
    have hL := bridgeDirection_gaussian e he
    change L m = _
    dsimp only [m]
    rw [← L.integral_comp_comm hI]
    have h := setIntegral_map (μ := γ) (s := Iic b) measurableSet_Iic (g := L) (f := id)
      (by fun_prop) hL.measurable.aemeasurable
    have hmL : Measure.map L γ = gaussianReal 0 1 := hL.map_eq
    simp only [id_eq] at h
    rw [hmL, gaussianReal_truncated_first_moment] at h
    exact h.symm
  have hd' : d = -gaussianPDFReal 0 1 b := by
    rw [← hd, real_inner_smul_right, real_inner_self_eq_norm_sq, he] at hLm
    simpa using hLm
  rw [← hd, hd']

end Diffuse
