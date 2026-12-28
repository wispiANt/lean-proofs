module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Joined.PriceSpectralGap

@[expose] public section

/-! Passing a bounded coordinate density to the difference of two draws. -/

open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal ComplexConjugate
noncomputable section

namespace Diffuse

def priceDifferenceLaw (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map (fun z : ℝ × ℝ => z.1-z.2)

instance priceDifferenceLaw_isProbability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (priceDifferenceLaw μ) := by
  unfold priceDifferenceLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem price_difference_density_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (C : ℝ≥0∞) (hC : μ ≤ C • volume) : priceDifferenceLaw μ ≤ C • volume := by
  apply Measure.le_iff.mpr
  intro A hA
  let F (z : ℝ × ℝ) := z.1-z.2
  have hm : Measurable F := by unfold F; fun_prop
  rw [priceDifferenceLaw,Measure.map_apply hm hA,Measure.prod_apply_symm (hm hA)]
  have h (y : ℝ) : μ ((fun x => (x,y)) ⁻¹' F ⁻¹' A) ≤ C*volume A := by
    have he : (fun x : ℝ => (x,y)) ⁻¹' F ⁻¹' A = (fun x : ℝ => x + -y) ⁻¹' A := by
      ext x
      exact iff_of_eq (congrArg (· ∈ A) (sub_eq_add_neg x y))
    rw [he]
    refine (hC _).trans_eq ?_
    rw [Measure.smul_apply,smul_eq_mul]
    rw [← Measure.map_apply (by fun_prop) hA,map_add_right_eq_self]
  refine (lintegral_mono h).trans_eq ?_
  rw [lintegral_const,measure_univ,mul_one,Measure.smul_apply,smul_eq_mul]

theorem price_difference_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : μ (Icc (-1:ℝ) 1)ᶜ = 0) : priceDifferenceLaw μ (Icc (-2:ℝ) 2)ᶜ = 0 := by
  have ha := mem_ae_iff.mpr h
  have hpa : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1 ∈ Icc (-1:ℝ) 1 := (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae ha
  have hpb : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.2 ∈ Icc (-1:ℝ) 1 := (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae ha
  have hb : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.1-z.2 ∈ Icc (-2:ℝ) 2 := by
    filter_upwards [hpa,hpb] with z hz hz'
    exact ⟨by linarith only [hz.1,hz'.2],by linarith only [hz.2,hz'.1]⟩
  rw [priceDifferenceLaw,Measure.map_apply (by fun_prop) measurableSet_Icc.compl,preimage_compl]
  exact mem_ae_iff.mp hb

theorem price_charFun_sq_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    ‖charFun μ s‖^2 = ∫ x, Real.cos (s*x) ∂priceDifferenceLaw μ := by
  have he : charFun (priceDifferenceLaw μ) s = charFun μ s * conj (charFun μ s) := by
    unfold priceDifferenceLaw
    rw [show (fun z : ℝ × ℝ => z.1-z.2) = (fun z : ℝ × ℝ => z.1+z.2) ∘
      Prod.map id Neg.neg from rfl,← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map μ μ measurable_id (by fun_prop),Measure.map_id,
      charFun_map_add_prod_eq_mul,Pi.mul_apply]
    have hNeg : (μ.map (Neg.neg : ℝ → ℝ)) = μ.map (fun x => (-1:ℝ) • x) := by simp
    rw [hNeg,charFun_map_smul,neg_one_smul,charFun_neg]
  have hi : Integrable (fun x : ℝ => Complex.exp (↑s*↑x*Complex.I)) (priceDifferenceLaw μ) :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Complex.norm_exp]
      simp)
  have hr := congrArg Complex.re he
  rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hr
  change (charFun (priceDifferenceLaw μ) s).re = ‖charFun μ s‖^2 at hr
  rw [charFun_apply_real] at hr
  have h := integral_re hi
  change (∫ x, (Complex.exp (↑s*↑x*Complex.I)).re ∂priceDifferenceLaw μ) =
    (∫ x, Complex.exp (↑s*↑x*Complex.I) ∂priceDifferenceLaw μ).re at h
  rw [← h] at hr
  simpa only [← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re] using hr.symm

end Diffuse
