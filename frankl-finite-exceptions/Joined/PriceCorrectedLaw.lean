module

public import Joined.PriceReweight
public import Joined.PriceSectionResolution
public import Joined.PriceVectorMomentMap

@[expose] public section

/-! Normalize the reweighted section while preserving the score margin,
the cap on directions, and the original carrier. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

set_option maxHeartbeats 1000000 in
theorem price_section_corrected_law {Ω : Type*} [MeasurableSpace Ω] {n q : ℕ}
    (μ : Measure Ω) [IsFiniteMeasure μ] (g : Ω → Vec n) (hg : Measurable g)
    (a : Fin q → Ω → ℝ) (ha : ∀ j, Measurable (a j))
    (H A η d c R : ℝ) (hH : 2 ≤ H) (hA : 1 ≤ A) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hn : 0 < n) (hd : 0 < d) (hR : 0 < R)
    (hSlab : H*(2*((Real.sqrt n*d)*R)+1/R^2) ≤ 1/4)
    (hc : c < (η/(8*A))*d/8) (hcd : c ≤ d/4)
    (hcap : μ.map g ≤ ENNReal.ofReal H • priceSphereLaw n)
    (haA : ∀ j x, |a j x| ≤ A)
    (hMass : |μ.real univ-1| ≤ η/(8*A))
    (hScore : ∀ j, (15/8)*η ≤ ∫ x, a j x ∂μ)
    (hMean : ‖∫ x, g x ∂μ‖ ≤ c) :
    ∃ ρ : Measure Ω, IsProbabilityMeasure ρ ∧ ρ ≪ μ ∧
      ρ.map g ≤ ENNReal.ofReal (2*H) • priceSphereLaw n ∧
      (∫ x, g x ∂ρ) = 0 ∧ ∀ j, (7/5)*η ≤ ∫ x, a j x ∂ρ := by
  let σ := priceSphereLaw n
  let κ := η/(8*A)
  have hH₀ : 0 ≤ H := by linarith
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ₁ : κ ≤ 1/8 := by
    unfold κ
    apply (div_le_iff₀ (by positivity : 0 < 8*A)).mpr
    linarith only [hη₁,hA]
  have hunit : ∀ᵐ x ∂μ, ‖g x‖ = 1 := by
    have hnull : μ.map g ≪ σ :=
      Measure.absolutelyContinuous_of_le_smul hcap
    have h := hnull.ae_le (priceSphereLaw_ae_unit hn)
    exact (ae_map_iff hg.aemeasurable (measurableSet_eq_fun continuous_norm.measurable measurable_const)).mp h
  have hgi : Integrable g μ :=
    (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (hunit.mono fun _ h => h.le)
  let ν := μ.map g
  have hMassν : ν.real univ = μ.real univ := by rw [map_measureReal_apply hg MeasurableSet.univ,preimage_univ]
  have hMeanν : (∫ x, x ∂ν) = ∫ x, g x ∂μ :=
    integral_map hg.aemeasurable continuous_id.aestronglyMeasurable
  have hUnitν : ∀ᵐ x ∂ν, ‖x‖ = 1 :=
    (ae_map_iff hg.aemeasurable (measurableSet_eq_fun continuous_norm.measurable measurable_const)).mpr hunit
  have hIntν : Integrable (fun x : Vec n => x) ν :=
    (integrable_const (1:ℝ)).mono' continuous_id.aestronglyMeasurable (hUnitν.mono fun _ h => h.le)
  have hdir (v : Vec n) (hv : ‖v‖ = 1) :
      d/8 ≤ ∫ x, max 0 ⟪v,g x⟫ ∂μ := by
    let L : Vec n →L[ℝ] ℝ := innerSL ℝ v
    let S : Set (Vec n) := {x | |L x| ≤ d}
    have hS : MeasurableSet S := measurableSet_le (continuous_abs.comp L.continuous).measurable measurable_const
    have hIncl : S ⊆ {x | |Real.sqrt n * ⟪v,x⟫| ≤ Real.sqrt n * d} := by
      intro x hx
      change |Real.sqrt n * L x| ≤ Real.sqrt n*d
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (show |L x| ≤ d from hx) (Real.sqrt_nonneg _)
    have hσ : σ.real S ≤ 2*((Real.sqrt n*d)*R)+1/R^2 :=
      (measureReal_mono hIncl).trans (priceSphereLaw_scaled_slab hn v hv _ R (by positivity) hR)
    have hν : ν.real S ≤ 1/4 := by
      have hFin : (ENNReal.ofReal H • σ) S ≠ ∞ := by
        rw [Measure.smul_apply,smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have h := ENNReal.toReal_mono hFin (hcap S)
      change ν.real S ≤ ((ENNReal.ofReal H) • σ).real S at h
      change ν.real S ≤ (ENNReal.ofReal H*σ S).toReal at h
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hH₀] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hσ hH₀).trans hSlab)
    have hMasslo : 3/4 ≤ ν.real univ := by
      rw [hMassν]
      have h := (abs_le.mp hMass).1
      change -(κ) ≤ μ.real univ-1 at h
      linarith only [h,hκ₁]
    have hMeanlo : |∫ x, L x ∂ν| ≤ d/4 := by
      rw [L.integral_comp_comm hIntν,hMeanν]
      exact ((abs_real_inner_le_norm v _).trans (by rw [hv,one_mul]; exact hMean)).trans hcd
    have hLower := price_direction_positive_lower ν v d hd.le
      (L.integrable_comp hIntν) hν hMasslo hMeanlo
    rw [integral_map hg.aemeasurable] at hLower
    · exact hLower
    · exact (continuous_const.max L.continuous).aestronglyMeasurable
  have hm : ‖∫ x, g x ∂μ‖ < κ*(d/8) :=
    hMean.trans_lt (by change c < κ*(d/8); convert hc using 1 <;> ring)
  obtain ⟨θ,hθ,hθB,hθm⟩ :=
    price_vector_reweight_mean μ g hg (hunit.mono fun _ h => h.le) (d/8) κ hκ hm hdir
  have hθ₀ (x : Ω) : 0 ≤ θ x := by linarith only [(hθB x).1,hκ₁]
  obtain ⟨hM,hMhi,hScore',_⟩ := price_reweight_scores μ a H A η hH₀ hA hη hη₁
    (fun j => (ha j).aestronglyMeasurable) (fun j => ae_of_all _ (haA j)) hScore
    (by have h := (abs_le.mp hMass).1; linarith only [h])
    (by have h := (abs_le.mp hMass).2; linarith only [h])
    θ hθ.aestronglyMeasurable (ae_of_all _ hθB)
  let M := ∫ x, θ x ∂μ
  have hM₀ : 0 < M := by linarith only [hM]
  let μ' := μ.withDensity (fun x => ENNReal.ofReal (θ x))
  have hμ' : μ' ≤ μ := by
    have hW := withDensity_mono (μ := μ) (f := fun x => ENNReal.ofReal (θ x)) (g := fun _ => (1:ℝ≥0∞))
      (ae_of_all _ fun x => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hθB x).2)
    simpa only [withDensity_const,one_smul] using hW
  haveI : IsFiniteMeasure μ' := isFiniteMeasure_of_le _ hμ'
  have hInt (F : Ω → ℝ) : (∫ x, F x ∂μ') = ∫ x, θ x * F x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hθ.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hθ₀ _),smul_eq_mul]
  have hμ'M : μ'.real univ = M := by simpa using hInt (fun _ => 1)
  have hμ'M' : μ' univ = ENNReal.ofReal M := by
    rw [← hμ'M,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let ρ := ENNReal.ofReal M⁻¹ • μ'
  refine ⟨ρ,⟨?_⟩,?_,?_,?_,?_⟩
  · change ENNReal.ofReal M⁻¹ * μ' univ = 1
    rw [hμ'M',← ENNReal.ofReal_mul (inv_nonneg.mpr hM₀.le),inv_mul_cancel₀ hM₀.ne',ENNReal.ofReal_one]
  · exact Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le hμ')
  · rw [Measure.map_smul _ hg.aemeasurable]
    have hC : ENNReal.ofReal M⁻¹ * ENNReal.ofReal H ≤ ENNReal.ofReal (2*H) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hM₀.le)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [inv_mul_eq_div]
        apply (div_le_iff₀ hM₀).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hM hH₀])
    intro X
    change ENNReal.ofReal M⁻¹ * (μ'.map g) X ≤ ENNReal.ofReal (2*H)*σ X
    have hX' := ((Measure.map_mono hμ' hg).trans hcap) X
    change (μ'.map g) X ≤ ENNReal.ofReal H * σ X at hX'
    calc
      _ ≤ ENNReal.ofReal M⁻¹ * (ENNReal.ofReal H * σ X) := by gcongr
      _ = (ENNReal.ofReal M⁻¹ * ENNReal.ofReal H) * σ X := by rw [mul_assoc]
      _ ≤ _ := by gcongr
  · rw [integral_smul_measure,integral_withDensity_eq_integral_toReal_smul hθ.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hθ₀ _),hθm,smul_zero]
  · intro j
    rw [integral_smul_measure,hInt,ENNReal.toReal_ofReal (inv_nonneg.mpr hM₀.le),smul_eq_mul,← div_eq_inv_mul]
    exact hScore' j

end Diffuse
