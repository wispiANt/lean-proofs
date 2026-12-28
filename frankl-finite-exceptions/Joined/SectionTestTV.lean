module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Joined.TestTransfer

@[expose] public section

/-! Total variation of the count marginal controls the distribution of
a test after adjoining the independent Gaussian vector. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Diffuse

private theorem finite_measure_bounded_integral_mono {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν)
    (f : X → ℝ) (hf : Measurable f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∫ x, f x ∂ν)-(∫ x, f x ∂μ) ∧
    (∫ x, f x ∂ν)-(∫ x, f x ∂μ) ≤ ν.real univ-μ.real univ := by
  let η := ν-μ
  letI : IsFiniteMeasure η := inferInstanceAs (IsFiniteMeasure (ν-μ))
  have he : η+μ = ν := Measure.sub_add_cancel_of_le h
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hB x).1]; exact (hB x).2)
  have heq : (∫ x, f x ∂ν)-(∫ x, f x ∂μ) = ∫ x, f x ∂η := by
    conv_lhs => rw [← he,integral_add_measure (hi η) (hi μ)]
    ring
  have hm : ν.real univ-μ.real univ = η.real univ := by
    rw [← he,measureReal_add_apply]
    ring
  rw [heq,hm]
  refine ⟨integral_nonneg fun x => (hB x).1,?_⟩
  have hz := integral_mono (hi η) (integrable_const (μ := η) (1:ℝ)) fun x => (hB x).2
  simpa only [integral_const,smul_eq_mul,mul_one] using hz

theorem section_bounded_test_tv {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : X → ℝ) (hf : Measurable f) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |(∫ x, f x ∂μ)-(∫ x, f x ∂ν)| ≤ tvDist μ ν := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition μ ν
  have hi (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hB x).1]; exact (hB x).2)
  have h₁ := finite_measure_bounded_integral_mono (μ.restrict s) (ν.restrict s) hs.le_on f hf hB
  have h₂ := finite_measure_bounded_integral_mono (ν.restrict sᶜ) (μ.restrict sᶜ) hs.ge_on_compl f hf hB
  have hm (ρ : Measure X) (S : Set X) : (ρ.restrict S).real univ = ρ.real S := by
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rfl
  rw [hm,hm] at h₁ h₂
  have hx := integral_add_compl hs.measurableSet (hi μ)
  have hy := integral_add_compl hs.measurableSet (hi ν)
  rw [hs.tvDist_eq,← hx,← hy,abs_le]
  exact ⟨by linarith only [h₁.1,h₁.2,h₂.1,h₂.2],by linarith only [h₁.1,h₁.2,h₂.1,h₂.2]⟩

theorem section_product_event_tv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (γ : Measure Y) [IsProbabilityMeasure γ] (A : Set (X × Y)) (hA : MeasurableSet A) :
    |(μ.prod γ).real A-(ν.prod γ).real A| ≤ tvDist μ ν := by
  let f (x : X) := γ.real (Prod.mk x ⁻¹' A)
  have hf : Measurable f := (measurable_measure_prodMk_left hA).ennreal_toReal
  have he (ρ : Measure X) [IsFiniteMeasure ρ] :
      (ρ.prod γ).real A = ∫ x, f x ∂ρ := by
    rw [measureReal_def,Measure.prod_apply hA]
    exact (integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)).symm
  rw [he μ,he ν]
  exact section_bounded_test_tv μ ν f hf (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

theorem section_product_cut_tv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (γ : Measure Y) [IsProbabilityMeasure γ]
    (F : X × Y → ℝ) (hF : Measurable F) (b : ℝ) :
    |cdf ((μ.prod γ).map F) b-cdf ((ν.prod γ).map F) b| ≤ tvDist μ ν := by
  letI : IsProbabilityMeasure ((μ.prod γ).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ((ν.prod γ).map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  rw [cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def,Measure.map_apply hF measurableSet_Iic,
    Measure.map_apply hF measurableSet_Iic]
  exact section_product_event_tv μ ν γ _ (hF measurableSet_Iic)

end Diffuse
