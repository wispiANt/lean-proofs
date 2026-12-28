module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

open MeasureTheory Set Metric Filter TopologicalSpace
open scoped ENNReal Topology

namespace WindowMerge

noncomputable section

/-- A coupling on one experiment gives the law comparison from the
probability of a large path-translation error. -/
theorem coupled_law_levyProkhorov_le {Ω E : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure Ω) (X Y : Ω → E) (hX : Measurable X) (hY : Measurable Y) (δ : ℝ≥0∞)
    (h : μ {ω | δ ≤ edist (X ω) (Y ω)} ≤ δ) :
    levyProkhorovEDist (μ.map X) (μ.map Y) ≤ δ := by
  apply levyProkhorovEDist_le_of_forall
  intro ε B hδε hε hB
  have hm : MeasurableSet (thickening ε.toReal B) := isOpen_thickening.measurableSet
  have hh {F G : Ω → E} (hF : Measurable F) (hG : Measurable G)
      (ht : μ {ω | δ ≤ edist (F ω) (G ω)} ≤ δ) :
      μ.map F B ≤ μ.map G (thickening ε.toReal B) + ε := by
    rw [Measure.map_apply hF hB,Measure.map_apply hG hm]
    have hsub : F ⁻¹' B ⊆ G ⁻¹' (thickening ε.toReal B) ∪ {ω | δ ≤ edist (F ω) (G ω)} := by
      intro ω hω
      by_cases hdist : δ ≤ edist (F ω) (G ω)
      · exact Or.inr hdist
      · refine Or.inl (mem_thickening_iff_exists_edist_lt _ _ |>.2 ?_)
        refine ⟨F ω,hω,?_⟩
        rw [ENNReal.ofReal_toReal hε.ne,edist_comm]
        exact (lt_of_not_ge hdist).trans hδε
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl (ht.trans hδε.le)))
  exact ⟨hh hX hY h,hh hY hX (by simpa only [edist_comm (Y _) (X _)] using h)⟩

theorem coupled_law_translation_converges {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : ∀ n, Measure (Ω n)) (X Y : ∀ n, Ω n → E) (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n))
    (h : ∀ δ : ℝ≥0∞, 0 < δ →
      Tendsto (fun n => μ n {ω | δ ≤ edist (X n ω) (Y n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n => levyProkhorovEDist ((μ n).map (X n)) ((μ n).map (Y n))) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro δ hδ
  filter_upwards [(h δ hδ).eventually_lt_const hδ] with n hn
  exact coupled_law_levyProkhorov_le (μ n) (X n) (Y n) (hX n) (hY n) δ hn.le

/-- Convergence in probability of the difference transfers the weak
limit, even when the coupled sampling spaces vary with the index. -/
theorem weak_limit_of_coupled_displacements {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {E : Type*} [PseudoMetricSpace E] [SeparableSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (X Y : ∀ n, Ω n → E) (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (ν : ProbabilityMeasure E)
    (h : ∀ δ : ℝ≥0∞, 0 < δ →
      Tendsto (fun n => (μ n : Measure (Ω n)) {ω | δ ≤ edist (X n ω) (Y n ω)}) atTop (𝓝 0))
    (hlim : Tendsto (fun n => (μ n).map (Y n)) atTop (𝓝 ν)) :
    Tendsto (fun n => (μ n).map (X n)) atTop (𝓝 ν) := by
  let E₀ := LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)
  have hYlim : Tendsto (fun n => E₀ ((μ n).map (Y n))) atTop (𝓝 (E₀ ν)) :=
    (E₀.continuous.tendsto ν).comp hlim
  have hdiff : Tendsto (fun n => edist (E₀ ((μ n).map (X n))) (E₀ ((μ n).map (Y n))))
      atTop (𝓝 0) := coupled_law_translation_converges (fun n => (μ n : Measure (Ω n))) X Y hX hY h
  have hXd := (tendsto_const_nhds (x := E₀ ν)).edist hYlim
  rw [edist_self] at hXd
  have hbound : Tendsto (fun n => edist (E₀ ((μ n).map (X n))) (E₀ ν)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hdiff.add hXd)
    · intro n
      exact zero_le
    · intro n
      exact edist_triangle_right _ _ _
  have hPX : Tendsto (fun n => E₀ ((μ n).map (X n))) atTop (𝓝 (E₀ ν)) :=
    tendsto_iff_edist_tendsto_0.2 hbound
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using
    (E₀.symm.continuous.tendsto (E₀ ν)).comp hPX

end
end WindowMerge
