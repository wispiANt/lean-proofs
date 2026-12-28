module

public import Chord.RoundingLaw
public import Chord.BernoulliQuota

@[expose] public section

/-! The laws of the unrounded and rounded sums. -/

open MeasureTheory ProbabilityTheory
open scoped unitInterval ProbabilityTheory

namespace Chord

noncomputable def roundingMeasure (d : ℕ) (μ : Measure ℝ) : Measure (Fin d → ℝ × I) :=
  Measure.pi (fun _ => roundedTrial μ)

noncomputable def unroundedSum {d : ℕ} (ω : Fin d → ℝ × I) : ℝ :=
  ∑ i, (ω i).1

noncomputable def roundedSum {d : ℕ} (ω : Fin d → ℝ × I) : ℝ :=
  ∑ i, roundOne (ω i).1 (ω i).2

theorem measurable_unroundedSum (d : ℕ) : Measurable (unroundedSum (d := d)) := by
  unfold unroundedSum
  fun_prop

theorem measurable_roundedSum (d : ℕ) : Measurable (roundedSum (d := d)) := by
  have hf := measurable_roundOne
  unfold roundedSum
  apply Finset.measurable_sum
  intro i _
  exact hf.comp (measurable_pi_apply i)

theorem roundedSum_discrete {d : ℕ} (ω : Fin d → ℝ × I) :
    ∃ n : ℕ, roundedSum ω = n := by
  classical
  refine ⟨∑ i : Fin d, if ((ω i).2 : ℝ) ≤ (ω i).1 then (1 : ℕ) else 0, ?_⟩
  push_cast
  simp only [roundedSum, roundOne]

instance roundedTrial_isProbability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (roundedTrial μ) := by
  unfold roundedTrial
  infer_instance

instance roundingMeasure_isProbability (d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (roundingMeasure d μ) := by
  unfold roundingMeasure
  infer_instance

theorem rounding_unrounded_law (d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (roundingMeasure d μ).map unroundedSum = iidSumLaw d μ := by
  rw [roundingMeasure, iidSumLaw]
  let f (v : Fin d → ℝ × I) := fun i => (v i).1
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    measurable_fst.comp (measurable_pi_apply i)
  have hmap : (Measure.pi (fun _ : Fin d => roundedTrial μ)).map f =
      Measure.pi (fun _ : Fin d => μ) := by
    have hσ (i : Fin d) : SigmaFinite ((roundedTrial μ).map (Prod.fst : ℝ × I → ℝ)) := by
      rw [(roundedTrial_fst μ).map_eq]
      infer_instance
    rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
    simp only [(roundedTrial_fst μ).map_eq]
  change (Measure.pi (fun _ : Fin d => roundedTrial μ)).map
    ((fun (y : Fin d → ℝ) => ∑ i, y i) ∘ f) = _
  rw [← Measure.map_map (measurable_iidSum d) hf, hmap]

theorem rounding_rounded_law (d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (m : I)
    (hm : (∫ y, y ∂μ) = m) :
    (roundingMeasure d μ).map roundedSum = Bin(ℝ,d,m) := by
  let g (p : ℝ × I) := roundOne p.1 p.2
  let ρ := (roundedTrial μ).map g
  have hg : Measurable g := measurable_roundOne
  have hρ : IsProbabilityMeasure ρ := ⟨by
    change (roundedTrial μ).map g Set.univ = 1
    rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hs : ∀ᵐ z ∂ρ, z ∈ ({0,1} : Set ℝ) :=
    (ae_map_iff (p := fun z : ℝ => z ∈ ({0,1} : Set ℝ)) hg.aemeasurable
      ((measurableSet_singleton (1 : ℝ)).insert 0)).mpr
      (ae_of_all _ fun p => roundOne_mem p.1 p.2)
  have hmean : (∫ z, z ∂ρ) = m := by
    change (∫ z, id z ∂(roundedTrial μ).map g) = m
    rw [integral_map hg.aemeasurable aestronglyMeasurable_id]
    exact (roundedTrial_mean hμ).trans hm
  rw [← iidSumLaw_eq_binomial d ρ m hs hmean, iidSumLaw, roundingMeasure]
  have hmvec : Measurable (fun (v : Fin d → ℝ × I) i => g (v i)) :=
    measurable_pi_iff.mpr fun i => hg.comp (measurable_pi_apply i)
  change (Measure.pi (fun _ : Fin d => roundedTrial μ)).map
    ((fun (y : Fin d → ℝ) => ∑ i, y i) ∘ (fun v i => g (v i))) = _
  rw [← Measure.map_map (measurable_iidSum d) hmvec,
    Measure.pi_map_pi (fun _ => hg.aemeasurable)]

end Chord
