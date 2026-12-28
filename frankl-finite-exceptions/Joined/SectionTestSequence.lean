module

public import Joined.SectionCellType
public import Joined.SectionFixedCDF
public import Joined.SectionVectorTestLaw

@[expose] public section

/-! The typed Poisson–Gaussian test converges under the paper's eventual
normalization and total variation hypothesis. -/

open Filter Set MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

theorem section_vector_test_cdf_limit {T ι : ℕ → Type*} [∀ i, Fintype (ι i)]
    [∀ i, MeasurableSpace (T i)] {M : ℕ → ℕ}
    (π : ∀ i, PMF (T i)) (counts : ∀ i, T i → ι i → ℝ)
    (hc : ∀ i, Measurable (counts i))
    (rate : ∀ i, ι i → ℝ≥0) (b : ∀ i, ι i → ℝ) (v : ∀ i, Vec (M i))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hSmall : ∀ᶠ i in atTop, (‖v i‖^2+∑ j, (rate i j:ℝ)*(b i j)^2 = 1) ∧
      0 ≤ ε i ∧ ∀ j, |b i j| ≤ ε i)
    (hTV : Tendsto (fun i => tvDist ((π i).toMeasure.map (counts i)) (sectionPoissonCounts (rate i))) atTop
      (𝓝 0)) :
    ∀ a, Tendsto (fun i => ((π i).toMeasure.prod (stdGaussian (Vec (M i)))).real
      (sectionTestSet (sectionCountScore (rate i) (b i) ∘ counts i) (v i) a)) atTop
      (𝓝 (cdf (gaussianReal 0 1) a)) := by
  classical
  let G := {i | (‖v i‖^2+∑ j, (rate i j:ℝ)*(b i j)^2 = 1) ∧ 0 ≤ ε i ∧ ∀ j, |b i j| ≤ ε i}
  have hG : ∀ᶠ i in atTop, i ∈ G := hSmall
  let rate' (i : ℕ) (j : ι i) := if i ∈ G then rate i j else 0
  let b' (i : ℕ) (j : ι i) := if i ∈ G then b i j else 0
  let v' (i : ℕ) : ℝ≥0 := if i ∈ G then (‖v i‖^2).toNNReal else 1
  let ε' (i : ℕ) := if i ∈ G then ε i else 0
  let μ₀ (i : ℕ) : ProbabilityMeasure (ι i → ℝ) :=
    ⟨(π i).toMeasure.map (counts i),(Measure.isProbabilityMeasure_map_iff (hc i).aemeasurable).mpr inferInstance⟩
  let μ (i : ℕ) : ProbabilityMeasure (ι i → ℝ) :=
    if i ∈ G then μ₀ i else ⟨sectionPoissonCounts (rate' i),inferInstance⟩
  have hVar (i : ℕ) : (v' i:ℝ)+∑ j, (rate' i j:ℝ)*(b' i j)^2 = 1 := by
    by_cases h : i ∈ G
    · simp only [rate',b',v',ite_eq_left h,Real.coe_toNNReal _ (sq_nonneg _)]
      exact h.1
    · simp [rate',b',v',h]
  have hε₀ (i : ℕ) : 0 ≤ ε' i := by
    by_cases h : i ∈ G
    · simpa only [ε',ite_eq_left h] using h.2.1
    · simp [ε',h]
  have hb (i : ℕ) (j : ι i) : |b' i j| ≤ ε' i := by
    by_cases h : i ∈ G
    · simpa only [b',ε',ite_eq_left h] using h.2.2 j
    · simp [b',ε',h]
  have hε' : Tendsto ε' atTop (𝓝 0) :=
    hε.congr' (hG.mono fun _ hi => by simp only [ε',ite_eq_left hi])
  have hTV' : Tendsto (fun i => tvDist (μ i : Measure (ι i → ℝ)) (sectionPoissonCounts (rate' i)))
      atTop (𝓝 0) := by
    refine hTV.congr' (hG.mono fun i hi => ?_)
    change _ = tvDist (μ i : Measure (ι i → ℝ)) (sectionPoissonCounts (rate' i))
    rw [show μ i = μ₀ i from ite_eq_left hi,show rate' i = rate i by funext j; simp only [rate',ite_eq_left hi]]
    rfl
  intro a
  refine (sectionActualTest_cdf_tendsto rate' b' v' ε' μ hVar hε₀ hb hε' hTV' a).congr'
    (hG.mono fun i hi => ?_)
  simp only [show μ i = μ₀ i from ite_eq_left hi,show rate' i = rate i by
    funext j; simp only [rate',ite_eq_left hi],show b' i = b i by funext j; simp only [b',ite_eq_left hi],
    v',ite_eq_left hi]
  exact (section_vector_test_map (π i).toMeasure (counts i) (hc i) (rate i) (b i) (v i) a).symm

end Diffuse
