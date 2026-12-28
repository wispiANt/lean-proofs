module

public import BoundProof.Bounded45.LowerTail
public import BoundProof.Bounded45.Inputs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

/-! The product-law part of the two limits for fixed deficit in §6. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Bounded45

noncomputable def iidSum (d : ℕ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  (ProbabilityMeasure.pi fun _ : Fin d => μ).map (fun x => ∑ i, x i)

set_option maxHeartbeats 1000000 in
theorem tendsto_iidSum {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (hμ : Tendsto μ l (𝓝 ν)) (d : ℕ) :
    Tendsto (fun i => iidSum d (μ i)) l (𝓝 (iidSum d ν)) := by
  have hcont : Continuous (fun law : ProbabilityMeasure ℝ =>
      ProbabilityMeasure.pi fun _ : Fin d => law) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
  have hp : Tendsto (fun i => ProbabilityMeasure.pi fun _ : Fin d => μ i) l
      (𝓝 (ProbabilityMeasure.pi fun _ : Fin d => ν)) :=
    (hcont.tendsto ν).comp hμ
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp
    (continuous_finsetSum _ fun i _ => continuous_apply i)

theorem measure_iidSum_Iic (d : ℕ) (μ : ProbabilityMeasure ℝ) (a : ℝ) :
    (iidSum d μ : Measure ℝ) (Set.Iic a) =
      (Measure.pi fun _ : Fin d => (μ : Measure ℝ)) {x | ∑ i, x i ≤ a} := by
  have hcont : Continuous (fun x : Fin d → ℝ => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  rw [iidSum, ProbabilityMeasure.map_apply' _ hcont.measurable.aemeasurable measurableSet_Iic]
  rfl

/-- The fixed-deficit tail estimate is stable under both weak limits once the
finite-sampling error has been removed. -/
theorem iidLowerTail_of_tendsto {ι : Type*} {l : Filter ι} {d : ℕ}
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {b : ι → ℝ} {a : ℝ} {v : ℝ≥0∞}
    (hμ : Tendsto μ l (𝓝 ν)) (hb : Tendsto b l (𝓝 a))
    (hv : ∃ᶠ i in l, v ≤ (Measure.pi fun _ : Fin d => (μ i : Measure ℝ)) {x | ∑ j, x j ≤ b i}) :
    v ≤ (Measure.pi fun _ : Fin d => (ν : Measure ℝ)) {x | ∑ j, x j ≤ a} := by
  rw [← measure_iidSum_Iic]
  apply lowerTail_of_tendsto (tendsto_iidSum hμ d) hb
  simpa only [measure_iidSum_Iic] using hv

/-- Compactness of the one-label laws on the unit interval. -/
theorem unitLawSubsequence (μ : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    ∃ ν, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) :=
  CompactSpace.tendsto_subseq μ

/-- The second fixed-deficit limit forces a Bernoulli optimizer under (I)
once the product laws have been obtained by the first limit. -/
theorem fixedLimit_extremizer {ι : Type*} {l : Filter ι} [NeBot l]
    (hI : InequalityI.{0}) (d : ℕ) (c lam : ℝ) (hd : 1 ≤ d) (hc : 1 ≤ c) (hlam : 0 < lam)
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {b v : ι → ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) (hsupp : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1)
    (hb : Tendsto b l (𝓝 (d * (∫ x, x ∂(ν : Measure ℝ)) / c - lam)))
    (hV : Tendsto v l (𝓝 (Chord.V d c lam))) (hpos : 0 < Chord.V d c lam)
    (hv : ∀ᶠ i in l,
      v i ≤ ((Measure.pi fun _ : Fin d => (μ i : Measure ℝ)) {x | ∑ j, x j ≤ b i}).toReal) :
    (∀ᵐ x ∂(ν : Measure ℝ), x = 0 ∨ x = 1) ∧
      ∃ K : ℕ, d * (∫ x, x ∂(ν : Measure ℝ)) / c - lam = K ∧ c * (K + lam) ≤ d ∧
        Chord.candidate d c lam K = Chord.V d c lam := by
  have hv' : ∀ᶠ i in l, ENNReal.ofReal (v i) ≤ (iidSum d (μ i) : Measure ℝ) (Set.Iic (b i)) :=
    hv.mono fun i hi => by
      rw [measure_iidSum_Iic]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 hi
  have hlim := lowerTail_of_tendsto_bounds (tendsto_iidSum hμ d) hb
    ((ENNReal.continuous_ofReal.tendsto _).comp hV) hv'
  rw [measure_iidSum_Iic] at hlim
  have hle := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hlim
  let P : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => (ν : Measure ℝ))
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hproj (i : Fin d) : MeasurePreserving (fun x : Fin d → ℝ => x i) P (ν : Measure ℝ) :=
    measurePreserving_eval _ i
  have hi := hI P hd hc hlam (fun i (x : Fin d → ℝ) => x i)
    (fun i => (hproj i).measurable)
    (iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id))
    (fun i j => (hproj i).map_eq.trans (hproj j).map_eq.symm)
    (fun i => by
      apply (ae_map_iff (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1)
        (hproj i).measurable.aemeasurable measurableSet_Icc).1
      simpa only [(hproj i).map_eq] using hsupp)
    (fun i => integral_eval (μ := fun _ : Fin d => (ν : Measure ℝ)) (i := i))
  obtain ⟨hBern, hK⟩ := hi.2 hpos (hi.1.antisymm hle)
  let j : Fin d := ⟨0, hd⟩
  have hj := (ae_map_iff (p := fun x : ℝ => x ∈ ({0, 1} : Set ℝ))
    (hproj j).measurable.aemeasurable
    ((measurableSet_singleton (1 : ℝ)).insert 0)).2 (hBern j)
  rw [(hproj j).map_eq] at hj
  exact ⟨hj.mono fun _ hw => by simpa using hw, hK⟩

end Bounded45
