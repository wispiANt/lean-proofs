module

public import Expectation

@[expose] public section

/-! Resampling an arbitrary subset of clocks leaves the product law unchanged. -/
open Finset MeasureTheory
noncomputable section
namespace TwoColours.Greedy
variable {V : Type} [Fintype V] [DecidableEq V] (μ : Measure ℝ) [IsProbabilityMeasure μ]

instance iid_probability : IsProbabilityMeasure (iid (V := V) μ) := by
  unfold iid
  infer_instance

omit [Fintype V] in
lemma resample_meas (U : Finset V) :
    Measurable (fun p : (V → ℝ) × (V → ℝ) => resample U p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ U
  · simp only [resample,hi,↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [resample,hi,↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_fst

theorem resample_preserving (U : Finset V) :
    MeasurePreserving (fun p : (V → ℝ) × (V → ℝ) => resample U p.1 p.2)
      ((iid μ).prod (iid μ)) (iid μ) := by
  refine ⟨resample_meas U, Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let a := fun i => if i ∈ U then Set.univ else s i
  let b := fun i => if i ∈ U then s i else Set.univ
  have he : (fun p : (V → ℝ) × (V → ℝ) => resample U p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi a) ×ˢ (Set.univ.pi b) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_prod]
    constructor
    · intro h
      constructor <;> intro i <;> by_cases hi : i ∈ U <;>
        simp [a,b,hi] <;> simpa [resample,hi] using h i
    · rintro ⟨h,k⟩ i
      by_cases hi : i ∈ U
      · simpa [b,hi,resample] using k i
      · simpa [a,hi,resample] using h i
  rw [Measure.map_apply (resample_meas U) (MeasurableSet.univ_pi hs),he,
    Measure.prod_prod,iid,Measure.pi_pi,Measure.pi_pi,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ U <;> simp [a,b,hi]

theorem resample_integral (U : Finset V) (f : (V → ℝ) → ℝ) (hf : Integrable f (iid μ)) :
    (∫ t, f t ∂iid μ) = ∫ σ, ∫ t, f (resample U σ t) ∂iid μ ∂iid μ := by
  have h := resample_preserving μ U
  have hi := (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  refine Eq.trans ?_ (integral_prod _ hi)
  have hmeas := hf.aestronglyMeasurable
  rw [← h.map_eq] at hmeas
  have H := integral_map h.measurable.aemeasurable hmeas
  rw [h.map_eq] at H
  exact H

lemma integrable_outcome (π : Finset V → ℝ) (L : List V) (g : Finset V → ℝ) :
    Integrable (fun t => g (outcome π L t)) (iid μ) := by
  apply (integrable_const (∑ Q : Finset V, ‖g Q‖)).mono' (outcome_meas π L g).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t =>
    single_le_sum (f := fun Q => ‖g Q‖) (fun _ _ => norm_nonneg _) (mem_univ _)

end TwoColours.Greedy
