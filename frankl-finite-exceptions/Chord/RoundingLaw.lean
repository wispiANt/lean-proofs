module

public import Chord.QuotaMoment
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

namespace Chord

noncomputable def roundOne (y : ℝ) (u : I) : ℝ :=
  if (u : ℝ) ≤ y then 1 else 0

theorem measurable_roundOne : Measurable (fun p : ℝ × I => roundOne p.1 p.2) :=
  measurable_const.ite (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
    measurable_fst) measurable_const

theorem roundOne_mem (y : ℝ) (u : I) : roundOne y u ∈ ({0,1} : Set ℝ) := by
  by_cases h : (u : ℝ) ≤ y <;> simp [roundOne, h]

theorem roundOne_integral (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ u : I, f (roundOne y u)) = y*f 1 + (1-y)*f 0 := by
  let C : Set I := Set.Iic (⟨y, hy⟩ : I)
  have heq (u : I) : f (roundOne y u) = C.indicator (fun _ => f 1) u +
      Cᶜ.indicator (fun _ => f 0) u := by
    by_cases h : u ∈ C
    · have h' : (u : ℝ) ≤ y := h
      simp [roundOne, h', h]
    · have h' : ¬ (u : ℝ) ≤ y := h
      simp [roundOne, h', h]
  have hv : (volume : Measure I).real C = y := by
    change (volume (Set.Iic (⟨y, hy⟩ : I))).toReal = y
    rw [unitInterval.volume_Iic, ENNReal.toReal_ofReal hy.1]
  simp_rw [heq]
  rw [integral_add ((integrable_const _).indicator measurableSet_Iic)
      ((integrable_const _).indicator measurableSet_Iic.compl),
    integral_indicator_const _ measurableSet_Iic,
    integral_indicator_const _ measurableSet_Iic.compl,
    measureReal_compl measurableSet_Iic, probReal_univ, hv, smul_eq_mul, smul_eq_mul]

noncomputable def roundedTrial (μ : Measure ℝ) : Measure (ℝ × I) := μ.prod volume

theorem roundedTrial_fst (μ : Measure ℝ) :
    MeasurePreserving Prod.fst (roundedTrial μ) μ := by
  refine ⟨measurable_fst, ?_⟩
  simp [roundedTrial, Measure.map_fst_prod]

theorem roundedTrial_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ) (g : ℝ → ℝ)
    (hf : Integrable f μ) :
    ∫ p, f p.1 * g (roundOne p.1 p.2) ∂roundedTrial μ =
      ∫ y, f y * (y*g 1+(1-y)*g 0) ∂μ := by
  have hg : Measurable (fun p : ℝ × I => g (roundOne p.1 p.2)) := by
    have heq (p : ℝ × I) :
        g (roundOne p.1 p.2) = if (p.2 : ℝ) ≤ p.1 then g 1 else g 0 := by
      by_cases h : (p.2 : ℝ) ≤ p.1 <;> simp [roundOne, h]
    simp_rw [heq]
    exact measurable_const.ite (measurableSet_le (measurable_subtype_coe.comp measurable_snd)
      measurable_fst) measurable_const
  have hI : Integrable (fun p : ℝ × I => f p.1 * g (roundOne p.1 p.2)) (μ.prod volume) := by
    apply ((hf.norm.comp_fst (volume : Measure I)).mul_const (max ‖g 1‖ ‖g 0‖)).mono'
      ((hf.comp_fst (volume : Measure I)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    apply ae_of_all
    intro p
    change ‖f p.1 * g (roundOne p.1 p.2)‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rcases roundOne_mem p.1 p.2 with h | h
    · rw [show roundOne p.1 p.2 = 0 from h]
      exact le_max_right _ _
    · rw [show roundOne p.1 p.2 = 1 from h]
      exact le_max_left _ _
  rw [roundedTrial, integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [hμ] with y hy
  change (∫ u : I, f y * g (roundOne y u)) = _
  rw [integral_const_mul, roundOne_integral y hy g]

theorem roundedTrial_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ p, roundOne p.1 p.2 ∂roundedTrial μ) = ∫ y, y ∂μ := by
  simpa using roundedTrial_integral hμ (fun _ => (1 : ℝ)) id (integrable_const 1)

end Chord
