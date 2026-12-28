module

public import Mathlib.Probability.CDF
public import Joined.TestLaw

@[expose] public section

/-! Transfer of the asymptotic half-line mass in §6.2 through a count-law
comparison, including thresholds that tend to zero. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Diffuse

theorem cdf_continuousAt_of_null_singletons (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (x : ℝ) :
    ContinuousAt (cdf μ) x := by
  apply (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [StieltjesFunction.rightLim_eq]
  have hz := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton] at hz
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hz.symm))

/-- Fixed-threshold errors tending to zero suffice to carry the Gaussian
model's nonpositive-side mass to the actual laws, at any cut tending to zero.
In §6.2 the count-law total variation comparison bounds these errors. -/
theorem testLaw_actual_cut_tendsto
    {model actual : ℕ → ProbabilityMeasure ℝ} (cut : ℕ → ℝ)
    (hmodel : Tendsto model atTop (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)))
    (hcompare : ∀ x : ℝ,
      Tendsto (fun n => cdf (actual n : Measure ℝ) x - cdf (model n : Measure ℝ) x) atTop (𝓝 0))
    (hcut : Tendsto cut atTop (𝓝 0)) :
    Tendsto (fun n => cdf (actual n : Measure ℝ) (cut n)) atTop (𝓝 (1 / 2)) := by
  let γ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hz : cdf γ 0 = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_Iic_zero]
  have hfixed (x : ℝ) : Tendsto (fun n => cdf (actual n : Measure ℝ) x) atTop (𝓝 (cdf γ x)) := by
    have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hmodel
      (E := Set.Iic x) (show γ (frontier (Set.Iic x)) = 0 by simp)
    have hfinite : γ (Set.Iic x) ≠ ⊤ := measure_ne_top _ _
    have hreal : Tendsto (fun n => cdf (model n : Measure ℝ) x) atTop (𝓝 (cdf γ x)) := by
      simpa only [cdf_eq_real, measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal hfinite).comp hm
    convert (hcompare x).add hreal using 1
    · ext n; simp
    · simp
  have hcont := cdf_continuousAt_of_null_singletons γ 0
  apply tendsto_order.2
  constructor
  · intro y hy
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually
      (lt_mem_nhds (show y < cdf γ 0 by rwa [hz])))
    have hx : y < cdf γ (-(δ / 2)) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      linarith)
    filter_upwards [(hfixed (-(δ / 2))).eventually (lt_mem_nhds hx),
        hcut.eventually (lt_mem_nhds (show -(δ / 2) < 0 by linarith))] with n hn hcn
    exact hn.trans_le (monotone_cdf _ hcn.le)
  · intro y hy
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.eventually
      (gt_mem_nhds (show cdf γ 0 < y by rwa [hz])))
    have hx : cdf γ (δ / 2) < y := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith)
    filter_upwards [(hfixed (δ / 2)).eventually (gt_mem_nhds hx),
        hcut.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity))] with n hn hcn
    exact (monotone_cdf _ hcn.le).trans_lt hn

private theorem coupledCut_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X G : Ω → ℝ) (c ε : ℝ) :
    μ.real {x | G x ≤ c - ε} - μ.real {x | ε < |X x - G x|} ≤ μ.real {x | X x ≤ c} ∧
      μ.real {x | X x ≤ c} ≤ μ.real {x | G x ≤ c + ε} + μ.real {x | ε < |X x - G x|} := by
  let bad : Set Ω := {x | ε < |X x - G x|}
  have h₁ : {x | G x ≤ c - ε} ⊆ {x | X x ≤ c} ∪ bad := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Or.inr hb
    · left
      have he : |X x - G x| ≤ ε := le_of_not_gt hb
      have hg : G x ≤ c - ε := hx
      exact (sub_le_iff_le_add.mp (abs_le.mp he).2).trans (by linarith)
  have h₂ : {x | X x ≤ c} ⊆ {x | G x ≤ c + ε} ∪ bad := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Or.inr hb
    · left
      have he : |X x - G x| ≤ ε := le_of_not_gt hb
      have hX : X x ≤ c := hx
      change G x ≤ c + ε
      linarith [(abs_le.mp he).1]
  refine ⟨?_, (measureReal_mono h₂).trans (measureReal_union_le _ _)⟩
  exact sub_le_iff_le_add.mpr ((measureReal_mono h₁).trans (measureReal_union_le _ _))

/-- Gaussian coupling yields the benchmark's half-line mass at a moving
normalized threshold, allowing the underlying spaces to vary. -/
theorem gaussian_coupled_cut_tendsto {Ω : ℕ → Type*} [m : ∀ i, MeasurableSpace (Ω i)]
    (μ : (i : ℕ) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X G : (i : ℕ) → Ω i → ℝ) (cut ε : ℕ → ℝ)
    (hG : ∀ i, MeasurePreserving (G i) (μ i) (gaussianReal 0 1))
    (hcut : Tendsto cut atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (herr : Tendsto (fun i => (μ i).real {x | ε i < |X i x - G i x|}) atTop (𝓝 0)) :
    Tendsto (fun i => (μ i).real {x | X i x ≤ cut i}) atTop (𝓝 (1 / 2)) := by
  let γ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hz : cdf γ 0 = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_Iic_zero]
  have hcont := cdf_continuousAt_of_null_singletons γ 0
  have hmap (i : ℕ) (c : ℝ) : (μ i).real {x | G i x ≤ c} = cdf γ c := by
    dsimp [γ]
    rw [cdf_eq_real, measureReal_def, measureReal_def, ← (hG i).map_eq,
      Measure.map_apply (hG i).measurable measurableSet_Iic]
    rfl
  have hl : Tendsto (fun i => cut i - ε i) atTop (𝓝 0) := by simpa using hcut.sub hε
  have hh : Tendsto (fun i => cut i + ε i) atTop (𝓝 0) := by simpa using hcut.add hε
  have hlo := hcont.tendsto.comp hl
  have hhi := hcont.tendsto.comp hh
  have hlo' : Tendsto (fun i => cdf γ (cut i - ε i) -
      (μ i).real {x | ε i < |X i x - G i x|}) atTop (𝓝 (1 / 2)) := by
    simpa [hz] using hlo.sub herr
  have hhi' : Tendsto (fun i => cdf γ (cut i + ε i) +
      (μ i).real {x | ε i < |X i x - G i x|}) atTop (𝓝 (1 / 2)) := by
    simpa [hz] using hhi.add herr
  refine hlo'.squeeze hhi' (fun i => ?_) (fun i => ?_)
  · simpa only [hmap] using (coupledCut_bounds (μ i) (X i) (G i) (cut i) (ε i)).1
  · simpa only [hmap] using (coupledCut_bounds (μ i) (X i) (G i) (cut i) (ε i)).2

/-- Gaussian coupling yields the benchmark's half-line mass at a moving
normalized threshold, allowing the underlying spaces to vary. -/
theorem gaussian_coupled_cut_eventually_tendsto {Ω : ℕ → Type*} [m : ∀ i, MeasurableSpace (Ω i)]
    (μ : (i : ℕ) → Measure (Ω i)) (hμ : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i))
    (X G : (i : ℕ) → Ω i → ℝ) (cut ε : ℕ → ℝ)
    (hG : ∀ᶠ i in atTop, MeasurePreserving (G i) (μ i) (gaussianReal 0 1))
    (hcut : Tendsto cut atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (herr : Tendsto (fun i => (μ i).real {x | ε i < |X i x - G i x|}) atTop (𝓝 0)) :
    Tendsto (fun i => (μ i).real {x | X i x ≤ cut i}) atTop (𝓝 (1 / 2)) := by
  let γ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hz : cdf γ 0 = 1 / 2 := by
    rw [cdf_eq_real, measureReal_def, gaussianReal_Iic_zero]
  have hcont := cdf_continuousAt_of_null_singletons γ 0
  have hmap (i : ℕ) (hi : MeasurePreserving (G i) (μ i) γ) (c : ℝ) : (μ i).real {x | G i x ≤ c} = cdf γ c := by
    rw [cdf_eq_real, measureReal_def, measureReal_def, ← hi.map_eq,
      Measure.map_apply hi.measurable measurableSet_Iic]
    rfl
  have hl : Tendsto (fun i => cut i - ε i) atTop (𝓝 0) := by simpa using hcut.sub hε
  have hh : Tendsto (fun i => cut i + ε i) atTop (𝓝 0) := by simpa using hcut.add hε
  have hlo := hcont.tendsto.comp hl
  have hhi := hcont.tendsto.comp hh
  have hlo' : Tendsto (fun i => cdf γ (cut i - ε i) -
      (μ i).real {x | ε i < |X i x - G i x|}) atTop (𝓝 (1 / 2)) := by
    simpa [hz] using hlo.sub herr
  have hhi' : Tendsto (fun i => cdf γ (cut i + ε i) +
      (μ i).real {x | ε i < |X i x - G i x|}) atTop (𝓝 (1 / 2)) := by
    simpa [hz] using hhi.add herr
  refine hlo'.squeeze' hhi' ?_ ?_
  · filter_upwards [hμ,hG] with i hμi hGi
    letI : IsProbabilityMeasure (μ i) := hμi
    simpa only [hmap i hGi] using (coupledCut_bounds (μ i) (X i) (G i) (cut i) (ε i)).1
  · filter_upwards [hμ,hG] with i hμi hGi
    letI : IsProbabilityMeasure (μ i) := hμi
    simpa only [hmap i hGi] using (coupledCut_bounds (μ i) (X i) (G i) (cut i) (ε i)).2

end Diffuse
