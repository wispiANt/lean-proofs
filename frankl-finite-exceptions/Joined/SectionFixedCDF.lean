module

public import Joined.SectionActualTest

@[expose] public section

/-! Fixed-cut convergence of the test under count-law total variation. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ProbabilityTheory ENNReal NNReal
noncomputable section
namespace Diffuse

set_option maxHeartbeats 750000 in
theorem sectionActualTest_cdf_tendsto {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (rate : ∀ n, ι n → ℝ≥0) (b : ∀ n, ι n → ℝ) (v : ℕ → ℝ≥0) (ε : ℕ → ℝ)
    (μ : ∀ n, ProbabilityMeasure (ι n → ℝ))
    (hvar : ∀ n, (v n : ℝ) + ∑ i, (rate n i : ℝ)*(b n i)^2 = 1)
    (hε : ∀ n, 0 ≤ ε n) (hb : ∀ n i, |b n i| ≤ ε n) (hsmall : Tendsto ε atTop (𝓝 0))
    (hTV : Tendsto (fun n => tvDist (μ n : Measure (ι n → ℝ)) (sectionPoissonCounts (rate n))) atTop (𝓝 0))
    (x : ℝ) :
    Tendsto (fun n => cdf (sectionActualTest (rate n) (b n) (v n) (μ n) : Measure ℝ) x)
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let actual (n : ℕ) := sectionActualTest (rate n) (b n) (v n) (μ n)
  let model (n : ℕ) := poissonGaussianTest (rate n) (b n) (v n)
  have hcmp (n : ℕ) (x : ℝ) : |cdf (actual n : Measure ℝ) x-cdf (model n : Measure ℝ) x| ≤
      tvDist (μ n : Measure (ι n → ℝ)) (sectionPoissonCounts (rate n)) := by
    let ν : ProbabilityMeasure (ι n → ℝ) := ⟨sectionPoissonCounts (rate n),inferInstance⟩
    let F (z : (ι n → ℝ) × ℝ) := sectionCountScore (rate n) (b n) z.1+z.2
    have hm : Measurable F := ((sectionCountScore_measurable (rate n) (b n)).comp measurable_fst).add measurable_snd
    have he : model n = sectionActualTest (rate n) (b n) (v n) ν :=
      (sectionActualTest_model _ _ _).symm
    rw [he]
    have h := section_product_cut_tv (μ n : Measure _) (ν : Measure _)
      (gaussianReal 0 (v n)) F hm x
    change |cdf (actual n : Measure ℝ) x -
      cdf (sectionActualTest (rate n) (b n) (v n) ν : Measure ℝ) x| ≤ _ at h
    exact h
  have hcmp' : Tendsto (fun n => cdf (actual n : Measure ℝ) x-cdf (model n : Measure ℝ) x)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_const_nhds.squeeze' hTV (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs]
    exact hcmp n x
  have hm : Tendsto model atTop (𝓝 (⟨gaussianReal 0 1,inferInstance⟩ : ProbabilityMeasure ℝ)) :=
    poissonGaussianTest_tendsto rate b v ε hvar hε hb hsmall
  let γ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hm
    (E := Set.Iic x) (show γ (frontier (Set.Iic x)) = 0 by simp)
  have hreal : Tendsto (fun n => cdf (model n : Measure ℝ) x) atTop (𝓝 (cdf γ x)) := by
    simpa only [cdf_eq_real, measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top γ (Set.Iic x))).comp h
  convert hcmp'.add hreal using 1
  · ext n; simp [actual]
  · simp [γ]

end Diffuse
