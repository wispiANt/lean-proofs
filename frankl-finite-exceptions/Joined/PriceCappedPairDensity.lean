module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Joined.PriceSpherePairDensity

@[expose] public section

/-! A spherical cap bound gives a uniform L² bound on the density of
the sum of two independent directions. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace Diffuse

set_option maxHeartbeats 850000 in
theorem price_capped_pair_density (n : ℕ) (hn : 2 ≤ n) (H : ℝ) (hH : 0 ≤ H)
    (μ : Measure (Vec (n+1))) [IsProbabilityMeasure μ]
    (hμ : μ ≤ ENNReal.ofReal H • priceSphereLaw (n+1)) :
    ∃ f : Vec (n+1) → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      priceSphereSum μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      Integrable f ∧ Integrable (fun x => (f x)^2) ∧
      ∫ x, (f x)^2 ≤ H^4 * ∫ x : Vec (n+1), (pricePairProfile n ‖x‖)^2 := by
  let σ := priceSphereLaw (n+1)
  let ψ (x : Vec (n+1)) := H^2*pricePairProfile n ‖x‖
  let D (x : Vec (n+1)) := ENNReal.ofReal (ψ x)
  let μ₂ := priceSphereSum μ
  let ν := (volume : Measure (Vec (n+1))).withDensity D
  have hψ : Measurable ψ := ((price_pairProfile_measurable n).comp continuous_norm.measurable).const_mul _
  have hψ₀ (x : Vec (n+1)) : 0 ≤ ψ x := mul_nonneg (sq_nonneg _) (price_pairProfile_nonneg _ _)
  have hψI : Integrable ψ := by
    have h := price_pairProfile_integrable_pow n 1 one_ne_zero (by omega)
    simp only [pow_one] at h
    exact h.const_mul _
  have hψ₂ : Integrable (fun x => (ψ x)^2) := by
    have h := price_pairProfile_integrable_pow n 2 (by decide) hn
    simpa only [ψ,mul_pow] using h.const_mul ((H^2)^2)
  have hν : μ₂ ≤ ν := by
    have hh : μ.prod μ ≤ ((ENNReal.ofReal H) • σ).prod ((ENNReal.ofReal H) • σ) :=
      Measure.prod_mono hμ hμ
    have ha : Measurable (fun p : Vec (n+1) × Vec (n+1) => p.1+p.2) := by fun_prop
    have hm := Measure.map_mono hh ha
    rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.map_smul _ ha.aemeasurable,
      ← ENNReal.ofReal_mul hH,← pow_two] at hm
    change μ₂ ≤ ENNReal.ofReal (H^2) • priceSphereSum σ at hm
    let S (x : Vec (n+1)) := ENNReal.ofReal (pricePairProfile n ‖x‖)
    have hS : Measurable S :=
      ((price_pairProfile_measurable n).comp continuous_norm.measurable).ennreal_ofReal
    have hD : priceSphereSum σ = volume.withDensity S := price_sphere_sum_density n hn
    rw [hD,← withDensity_smul' _ S ENNReal.ofReal_ne_top] at hm
    exact hm.trans_eq (withDensity_congr_ae (ae_of_all _ fun x => by
      change ENNReal.ofReal (H^2) * ENNReal.ofReal (pricePairProfile n ‖x‖) = _
      rw [← ENNReal.ofReal_mul (sq_nonneg H)]))
  haveI : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change (volume.withDensity D) Set.univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hψI (ae_of_all _ hψ₀)]
    exact ENNReal.ofReal_lt_top
  let k (x : Vec (n+1)) := min 1 (μ₂.rnDeriv ν x)
  have hk : Measurable k := measurable_const.min (Measure.measurable_rnDeriv _ _)
  have hk₁ (x : Vec (n+1)) : k x ≤ 1 := min_le_left _ _
  have hk' : μ₂.rnDeriv ν =ᵐ[ν] k :=
    (Measure.rnDeriv_le_one_of_le hν).mono fun _ h => (min_eq_right h).symm
  let f (x : Vec (n+1)) := ψ x*(k x).toReal
  have hf : Measurable f := hψ.mul hk.ennreal_toReal
  have hf₀ (x : Vec (n+1)) : 0 ≤ f x := mul_nonneg (hψ₀ x) ENNReal.toReal_nonneg
  have hfB (x : Vec (n+1)) : f x ≤ ψ x := mul_le_of_le_one_right (hψ₀ x)
    (by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hk₁ x))
  have hD : μ₂ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [← Measure.withDensity_rnDeriv_eq μ₂ ν (Measure.absolutelyContinuous_of_le hν),
      withDensity_congr_ae hk']
    change ((volume : Measure (Vec (n+1))).withDensity D).withDensity k = _
    rw [← withDensity_mul _ hψ.ennreal_ofReal hk]
    exact withDensity_congr_ae (ae_of_all _ fun x => by
      change ENNReal.ofReal (ψ x)*k x = ENNReal.ofReal (ψ x*(k x).toReal)
      rw [ENNReal.ofReal_mul (hψ₀ x),ENNReal.ofReal_toReal ((hk₁ x).trans_lt ENNReal.one_lt_top).ne])
  have hSq (x : Vec (n+1)) : f x^2 ≤ (ψ x)^2 :=
    pow_le_pow_left₀ (hf₀ x) (hfB x) 2
  have hfi : Integrable f :=
    hψI.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hf₀ x)]
      exact hfB x)
  have hfi₂ : Integrable (fun x => f x^2) :=
    hψ₂.mono' (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hSq x)
  refine ⟨f,hf,hf₀,hD,hfi,hfi₂,(integral_mono hfi₂ hψ₂ hSq).trans_eq ?_⟩
  simp only [ψ,mul_pow,integral_const_mul]
  congr 1
  ring

end Diffuse
