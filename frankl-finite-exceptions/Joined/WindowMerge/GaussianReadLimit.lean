module

public import Joined.WindowMerge.GaussianSmoothing
public import Joined.WindowMerge.JointTestWeakLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BoundedContinuousFunction
namespace WindowMerge
noncomputable section
theorem score_pair_marginals {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (X : ∀ n, Ω n → ℝ × ℝ)
    (hX : ∀ n, Measurable (X n)) (P Q : ProbabilityMeasure ℝ)
    (hl : Tendsto (fun n => (μ n).map (X n)) atTop
      (𝓝 (⟨(P : Measure ℝ).prod (Q : Measure ℝ),inferInstance⟩ : ProbabilityMeasure (ℝ × ℝ)))) :
    Tendsto (fun n => (μ n).map (Prod.fst ∘ X n)) atTop (𝓝 P) ∧
    Tendsto (fun n => (μ n).map (Prod.snd ∘ X n)) atTop (𝓝 Q) := by
  constructor
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl continuous_fst
    convert h using 1
    · funext n
      apply Subtype.ext
      exact (Measure.map_map measurable_fst (hX n)).symm
    · congr 1
      apply Subtype.ext
      exact (measurePreserving_fst (μ := (P : Measure ℝ)) (ν := (Q : Measure ℝ))).map_eq.symm
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl continuous_snd
    convert h using 1
    · funext n
      apply Subtype.ext
      exact (Measure.map_map measurable_snd (hX n)).symm
    · congr 1
      apply Subtype.ext
      exact (measurePreserving_snd (μ := (P : Measure ℝ)) (ν := (Q : Measure ℝ))).map_eq.symm


theorem gaussian_read_product {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (X : ∀ n, Ω n → ℝ × ℝ)
    (hX : ∀ n, Measurable (X n)) (a b : ℝ≥0) (s t : ℝ)
    (hl : Tendsto (fun n => (μ n).map (X n)) atTop
      (𝓝 (⟨(gaussianReal (-s) a).prod (gaussianReal (-t) b),inferInstance⟩ :
        ProbabilityMeasure (ℝ × ℝ))))
    (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) :
    Tendsto (fun n => ∫ x, f (X n x).1*f (X n x).2 ∂(μ n : Measure (Ω n))) atTop
      (𝓝 ((∫ x, f (x-s) ∂gaussianReal 0 a)*(∫ x, f (x-t) ∂gaussianReal 0 b))) := by
  let F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M (by simpa using hM)
  have he (r : ℝ) (u : ℝ≥0) :
      (∫ x, f (x-r) ∂gaussianReal 0 u) = ∫ x, f x ∂gaussianReal (-r) u := by
    rw [← integral_map (μ := gaussianReal 0 u) (show Measurable (fun x : ℝ => x-r) from measurable_id.sub_const r).aemeasurable
      hf.measurable.aestronglyMeasurable,gaussianReal_map_sub_const,zero_sub]
  rw [he,he]
  refine coupled_product_test_limit μ X X hX hX ⟨gaussianReal (-s) a,inferInstance⟩
    ⟨gaussianReal (-t) b,inferInstance⟩ F F ?_ hl
  intro δ hδ
  simp [not_le.mpr hδ]

theorem translated_integral_info (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ) (hM : ∀ x, |f x| ≤ M) :
    Measurable (fun s => ∫ x, f (x-s) ∂μ) ∧ ∀ s, |∫ x, f (x-s) ∂μ| ≤ M := by
  constructor
  · exact (hf.measurable.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable.integral_prod_right'.measurable
  intro s
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f (x-s)) (C := M)
    (Eventually.of_forall fun x => by simpa using hM (x-s))
end
end WindowMerge
