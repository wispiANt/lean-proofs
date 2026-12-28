module

public import Mathlib.MeasureTheory.Group.Convolution
public import Joined.PriceCharacteristicL4
public import Joined.PriceScaledFourier

@[expose] public section

/-! Continuous densities of repeated spherical sums, given integrable
Fourier powers. -/

open Set Filter MeasureTheory ProbabilityTheory FourierTransform
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

def priceSampleSum {n : ℕ} (μ : Measure (Vec n)) (m : ℕ) : Measure (Vec n) :=
  (Measure.pi (fun _ : Fin m => μ)).map (fun p => ∑ i, p i)

instance priceSampleSum_probability {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (priceSampleSum μ m) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem price_sampleSum_charFun {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ] (m : ℕ) (t : Vec n) :
    charFun (priceSampleSum μ m) t = (charFun μ t)^m := by
  have h := congrFun (charFun_map_sum_pi_eq_prod (fun _ : Fin m => μ)) t
  simpa only [priceSampleSum,Finset.prod_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

theorem price_sampleSum_add {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ] (a b : ℕ) :
    priceSampleSum μ (a+b) =
      ((priceSampleSum μ a).prod (priceSampleSum μ b)).map (fun p : Vec n × Vec n => p.1+p.2) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_add_prod_eq_mul,Pi.mul_apply,price_sampleSum_charFun,price_sampleSum_charFun,
    price_sampleSum_charFun,pow_add]

theorem price_sampleSum_pair {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ] :
    priceSampleSum μ 2 = priceSphereSum μ := by
  apply Measure.ext_of_charFun
  funext t
  rw [price_sampleSum_charFun,priceSphereSum,charFun_map_add_prod_eq_mul,Pi.mul_apply,pow_two]

theorem price_sampleSum_ac {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ]
    (hμ : priceSphereSum μ ≪ volume) (m : ℕ) (hm : 2 ≤ m) :
    priceSampleSum μ m ≪ volume := by
  rw [← Nat.sub_add_cancel hm,price_sampleSum_add,price_sampleSum_pair]
  exact Measure.conv_absolutelyContinuous (μ := priceSampleSum μ (m-2)) hμ

theorem price_fourierInv_density {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hχ : Integrable (priceFourierCharacteristic μ)) :
    let p (x : Vec n) := (𝓕⁻ (priceFourierCharacteristic μ) x).re
    Continuous p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
      (∀ x, p x ≤ ∫ t, ‖priceFourierCharacteristic μ t‖) ∧
      p 0 = (∫ t, priceFourierCharacteristic μ t).re := by
  intro p
  let f (x : Vec n) := (μ.rnDeriv volume x).toReal
  let fC (x : Vec n) := (f x : ℂ)
  have hfm : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hf₀ (x : Vec n) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hfi : Integrable f := integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ Set.univ))
  have hμf : μ = (volume : Measure (Vec n)).withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
    apply withDensity_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top μ volume] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hFourier : priceFourierCharacteristic μ = 𝓕 fC :=
    hμf ▸ price_fourierCharacteristic_density f hfm hf₀
  have hAE : p =ᵐ[volume] f := by
    have ht := price_fourierInv_ae_eq fC hfi.ofReal (hFourier ▸ hχ)
    have ht' := ht.mono fun x hx => congrArg Complex.re hx
    rw [← hFourier] at ht'
    exact ht'
  have hc : Continuous p := Complex.continuous_re.comp (price_fourierInv_continuous _ hχ)
  have hp (x : Vec n) : 0 ≤ p x := by
    by_contra! h
    let S := {x | p x < 0}
    have hS : IsOpen S := isOpen_lt hc continuous_const
    have ht : (volume : Measure (Vec n)) S = 0 := by
      have hmem : Sᶜ ∈ ae (volume : Measure (Vec n)) := by
        filter_upwards [hAE] with y hy
        change ¬p y < 0
        rw [hy]
        exact not_lt_of_ge (hf₀ y)
      simpa only [compl_compl] using mem_ae_iff.mp hmem
    exact (hS.measure_pos _ ⟨x,h⟩).ne' ht
  refine ⟨hc,hp,hfi.congr hAE.symm,?_,?_,?_⟩
  · rw [hμf]
    exact withDensity_congr_ae (hAE.mono fun x hx => congrArg ENNReal.ofReal hx.symm)
  · intro x
    change (𝓕⁻ (priceFourierCharacteristic μ) x).re ≤ _
    exact (Complex.re_le_norm _).trans (by
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm _ _)
  · change (𝓕⁻ (priceFourierCharacteristic μ) (0:Vec n)).re = _
    rw [Real.fourierInv_eq']
    simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]

theorem price_sampleSum_continuous_density {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ]
    (hμ : priceSphereSum μ ≪ volume) (m : ℕ) (hm : 2 ≤ m)
    (hχ : Integrable (fun t => (priceFourierCharacteristic μ t)^m)) :
    let p (x : Vec n) := (𝓕⁻ (fun t => (priceFourierCharacteristic μ t)^m) x).re
    Continuous p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p ∧
      priceSampleSum μ m = volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
      (∀ x, p x ≤ ∫ t, ‖priceFourierCharacteristic μ t‖^m) ∧
      p 0 = (∫ t, (priceFourierCharacteristic μ t)^m).re := by
  have he : priceFourierCharacteristic (priceSampleSum μ m) = fun t => (priceFourierCharacteristic μ t)^m := by
    funext t
    simp only [priceFourierCharacteristic,price_sampleSum_charFun]
  have h := price_fourierInv_density (priceSampleSum μ m) (price_sampleSum_ac μ hμ m hm) (he.symm ▸ hχ)
  rw [he] at h
  simpa only [norm_pow] using h

end Diffuse
