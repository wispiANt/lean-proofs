module

public import Mathlib.Probability.Independence.CharacteristicFunction
public import Joined.PriceCappedPairDensity
public import Joined.PriceFourierIntegrable

@[expose] public section

/-! The Fourier-normalized characteristic function has uniformly
integrable fourth power under a spherical domination bound. -/

open Set Filter MeasureTheory ProbabilityTheory FourierTransform
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

def priceFourierCharacteristic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (t : E) : ℂ :=
  charFun μ ((-2*Real.pi) • t)

theorem price_fourierCharacteristic_density {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) :
    priceFourierCharacteristic (volume.withDensity (fun x => ENNReal.ofReal (f x))) =
      𝓕 (fun x => (f x : ℂ)) := by
  funext t
  rw [priceFourierCharacteristic,charFun_apply,Real.fourier_eq',
    integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (ENNReal.ofReal (f x)).toReal • Complex.exp (↑⟪x,(-2*Real.pi) • t⟫*Complex.I) =
      Complex.exp (↑(-2*Real.pi*⟪x,t⟫)*Complex.I) • (f x:ℂ)
    rw [real_inner_smul_right,ENNReal.toReal_ofReal (h₀ x),Complex.real_smul,smul_eq_mul,mul_comm]

theorem price_fourierCharacteristic_sum {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ] (t : Vec n) :
    priceFourierCharacteristic (priceSphereSum μ) t = (priceFourierCharacteristic μ t)^2 := by
  simp only [priceSphereSum,priceFourierCharacteristic,charFun_map_add_prod_eq_mul,Pi.mul_apply,pow_two]

theorem price_fourierCharacteristic_L4 (n : ℕ) (hn : 2 ≤ n) (H : ℝ) (hH : 0 ≤ H)
    (μ : Measure (Vec (n+1))) [IsProbabilityMeasure μ] (hμ : μ ≤ ENNReal.ofReal H • priceSphereLaw (n+1)) :
    Integrable (fun t => ‖priceFourierCharacteristic μ t‖^4) ∧
      (∫ t, ‖priceFourierCharacteristic μ t‖^4) ≤ H^4*∫ x : Vec (n+1), (pricePairProfile n ‖x‖)^2 := by
  obtain ⟨f,hf,hf₀,hμf,hfi,hfi₂,hfB⟩ := price_capped_pair_density n hn H hH μ hμ
  let fC (x : Vec (n+1)) := (f x : ℂ)
  have hfiC : Integrable fC := hfi.ofReal
  have hfm : MemLp fC 2 volume := by
    have h : MemLp f 2 volume := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hfi₂
    exact Complex.ofRealCLM.comp_memLp' h
  obtain ⟨hFourier,hNorm⟩ := price_fourier_L2_norm fC hfiC hfm
  have he (t : Vec (n+1)) : ‖𝓕 fC t‖^2 = ‖priceFourierCharacteristic μ t‖^4 := by
    have h := congrFun (price_fourierCharacteristic_density f hf hf₀) t
    rw [← hμf,price_fourierCharacteristic_sum] at h
    rw [show 𝓕 fC t = _ from h.symm,norm_pow,← pow_mul]
  have hFour (g : Vec (n+1) → ℂ) (h : MemLp g 2 volume) :
      ‖h.toLp g‖^2 = ∫ x, ‖g x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx]
    simp [RCLike.inner_apply']
  have hInt : Integrable (fun t => ‖𝓕 fC t‖^2) :=
    ((memLp_two_iff_integrable_sq hFourier.norm.aestronglyMeasurable).mp hFourier.norm)
  have hEq := congrArg (fun a : ℝ => a^2) hNorm
  rw [hFour _ hFourier,hFour _ hfm] at hEq
  simp_rw [he] at hInt hEq
  simp only [fC,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hEq
  exact ⟨hInt,hEq.trans_le hfB⟩

end Diffuse
