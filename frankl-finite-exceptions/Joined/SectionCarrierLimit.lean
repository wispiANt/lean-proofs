module

public import Joined.SectionEndProjection
public import Joined.SectionVectorTestLaw

@[expose] public section

/-! The section, translated section, enlarged carrier, and count test
have the same asymptotic event up to a vanishing probability. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology symmDiff
noncomputable section

namespace Diffuse

theorem section_carrier_mass_limit {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (E A : ∀ i, Set (Ω i)) (F : ∀ i, Ω i → ℝ) (ε lower density err : ℕ → ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hA : ∀ i, MeasurableSet (A i))
    (hF : ∀ i, Measurable (F i)) (hAE : ∀ᶠ i in atTop, A i ⊆ E i)
    (hDensity : ∀ᶠ i in atTop, lower i ≤ density i ∧ density i ≤ (μ i).real (A i)+err i)
    (hLower : Tendsto lower atTop (𝓝 (1/2))) (hErr : Tendsto err atTop (𝓝 0))
    (hCut₀ : Tendsto (fun i => (μ i).real {x | F i x ≤ 0}) atTop (𝓝 (1/2)))
    (hCutε : Tendsto (fun i => (μ i).real {x | F i x ≤ ε i}) atTop (𝓝 (1/2)))
    (hExcess : Tendsto (fun i => (μ i).real {x | x ∈ E i ∧ ε i < F i x}) atTop (𝓝 0)) :
    Tendsto (fun i => (μ i).real (E i ∆ {x | F i x ≤ 0})) atTop (𝓝 0) ∧
    Tendsto (fun i => (μ i).real (A i ∆ {x | F i x ≤ 0})) atTop (𝓝 0) ∧
    Tendsto density atTop (𝓝 (1/2)) := by
  let T (i : ℕ) : Set (Ω i) := {x | F i x ≤ 0}
  let U (i : ℕ) : Set (Ω i) := {x | F i x ≤ ε i}
  let B (i : ℕ) := lower i-err i
  have hT (i : ℕ) : MeasurableSet (T i) := hF i measurableSet_Iic
  have hU (i : ℕ) : MeasurableSet (U i) := hF i measurableSet_Iic
  have hEx : Tendsto (fun i => (μ i).real (E i \ T i)) atTop (𝓝 0) := by
    have hB : Tendsto (fun i => |(μ i).real (U i)-(μ i).real (T i)|) atTop (𝓝 0) := by
      simpa only [sub_self,abs_zero] using (hCutε.sub hCut₀).abs
    have hS := hExcess.add hB
    rw [add_zero] at hS
    refine tendsto_const_nhds.squeeze' hS (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun i => ?_)
    have hs : E i \ T i ⊆ (E i \ U i) ∪ (U i \ T i) := by
      intro x hx
      by_cases h : x ∈ U i
      · exact Or.inr ⟨h,hx.2⟩
      · exact Or.inl ⟨hx.1,h⟩
    have hδ : (μ i).real (U i \ T i) ≤ |(μ i).real (U i)-(μ i).real (T i)| := by
      by_cases hh : 0 ≤ ε i
      · have hTU : T i ⊆ U i := fun _ hx => (show _ ≤ (0:ℝ) from hx).trans hh
        rw [measureReal_sdiff hTU (hT i)]
        exact le_abs_self _
      · have he : U i \ T i = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          exact fun _ hx => hx.2 ((show _ ≤ ε i from hx.1).trans (le_of_not_ge hh))
        rw [he,measureReal_empty]
        exact abs_nonneg _
    have he : E i \ U i = {x | x ∈ E i ∧ ε i < F i x} := by
      ext x
      simp only [Set.mem_sdiff,Set.mem_setOf_eq,U,not_le]
    exact ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans
      (add_le_add (by rw [he]) hδ)
  have hAL : ∀ᶠ i in atTop, B i ≤ (μ i).real (A i) := hDensity.mono fun i hi => by
    dsimp [B]
    linarith only [hi.1,hi.2]
  have hEL : ∀ᶠ i in atTop, B i ≤ (μ i).real (E i) := by
    filter_upwards [hAL,hAE] with i hi he
    exact hi.trans (measureReal_mono he)
  have hB : Tendsto B atTop (𝓝 (1/2)) := by simpa only [B,sub_zero] using hLower.sub hErr
  obtain ⟨hET,hElim⟩ := mass_sandwich_tendsto μ E T B (1/2) hE hT hEL hB hCut₀ hEx
  have hXA : Tendsto (fun i => (μ i).real (A i \ T i)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hEx (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    exact hAE.mono fun i hi => measureReal_mono (sdiff_subset_sdiff_left hi)
  obtain ⟨hAT,hAlim⟩ := mass_sandwich_tendsto μ A T B (1/2) hA hT hAL hB hCut₀ hXA
  refine ⟨hET,hAT,hLower.squeeze' ?_ (hDensity.mono fun _ h => h.1)
    (hDensity.mono fun _ h => h.2)⟩
  simpa only [add_zero] using hAlim.add hErr

end Diffuse
