module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Joined.PriceSumDensity

@[expose] public section

/-! Equality at zero between the continuous sum density and the overlap
of the two group densities. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace Diffuse

theorem price_density_overlap {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ]
    (a b : ℕ) (f g h : Vec n → ℝ) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfI : Integrable f) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hh₀ : ∀ x, 0 ≤ h x)
    (M : ℝ) (hM : ∀ x, g x ≤ M)
    (ha : priceSampleSum μ a = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hb : priceSampleSum μ b = volume.withDensity (fun x => ENNReal.ofReal (g x)))
    (hab : priceSampleSum μ (a+b) = volume.withDensity (fun x => ENNReal.ofReal (h x))) :
    h 0 = ∫ y, f y*g (-y) := by
  let J (x y : Vec n) := f y*g (-y+x)
  let F (x : Vec n) := ∫ y, J x y
  have hMeas (x : Vec n) : Continuous (J x) := hf.mul (hg.comp (continuous_neg.add continuous_const))
  have h₀ (x y : Vec n) : 0 ≤ J x y := mul_nonneg (hf₀ _) (hg₀ _)
  have hDom (x y : Vec n) : ‖J x y‖ ≤ M*f y := by
    rw [Real.norm_of_nonneg (h₀ x y),mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (hf₀ _)
  have hI (x : Vec n) : Integrable (J x) :=
    (hfI.const_mul M).mono' (hMeas x).aestronglyMeasurable (ae_of_all _ (hDom x))
  have hF : Continuous F := continuous_of_dominated (fun x => (hMeas x).aestronglyMeasurable)
    (fun x => ae_of_all _ (hDom x)) (hfI.const_mul M)
    (ae_of_all _ fun y => continuous_const.mul (hg.comp (continuous_const.add continuous_id)))
  have hF₀ (x : Vec n) : 0 ≤ F x := integral_nonneg (h₀ x)
  have hConv : priceSampleSum μ (a+b) = volume.withDensity (fun x => ENNReal.ofReal (F x)) := by
    rw [price_sampleSum_add,ha,hb]
    change (_ ∗ _ : Measure (Vec n)) = _
    rw [conv_withDensity_eq_lconvolution hf.measurable.ennreal_ofReal hg.measurable.ennreal_ofReal]
    apply withDensity_congr_ae
    exact ae_of_all _ fun x => by
      change ((_ ⋆ₗ _) x) = ENNReal.ofReal (F x)
      rw [lconvolution_def,ofReal_integral_eq_lintegral_ofReal (hI x) (ae_of_all _ (h₀ x))]
      exact lintegral_congr fun y => (ENNReal.ofReal_mul (hf₀ y)).symm
  have he : (fun x => ENNReal.ofReal (h x)) =ᵐ[volume] (fun x => ENNReal.ofReal (F x)) :=
    (withDensity_eq_iff_of_sigmaFinite hh.measurable.ennreal_ofReal.aemeasurable
      hF.measurable.ennreal_ofReal.aemeasurable).mp (hab.symm.trans hConv)
  have he' : h =ᵐ[volume] F := he.mono fun x hx => by
    simpa only [ENNReal.toReal_ofReal (hh₀ x),ENNReal.toReal_ofReal (hF₀ x)] using
      congrArg ENNReal.toReal hx
  have hEq := Measure.eq_of_ae_eq he' hh hF
  simpa only [F,J,add_zero] using congrFun hEq 0

end Diffuse
