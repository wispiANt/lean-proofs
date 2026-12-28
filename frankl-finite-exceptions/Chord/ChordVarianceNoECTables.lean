module

public import Chord.ECBoxFull
public import Chord.KBoxFull
public import Chord.ChordClosingVarianceGeometry

@[expose] public section

/-! Lemma 10 on the full range, with no table of rows: E, C and both curvature estimates come from the box covers. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

theorem chordVarianceRangeEstimates (d : ℕ) : ChordVarianceRangeEstimates d := by
  intro m δ V hm hδ hV hcap
  have hV₀ : 0 ≤ V := (show 0 ≤ lowerEOriginVariance m δ by
    have h₀ : 0 ≤ δ := by linarith only [hδ.1,hm.2]
    have h₁ : 0 ≤ 1-m := by linarith only [hm.2]
    unfold lowerEOriginVariance
    positivity).trans hV
  have h := pointwiseEC ⟨hm.1,hm.2.le⟩ hδ hV₀ hV hcap
  exact ⟨h.1,h.2,fun _ ha => (curvature_refined ha hm hδ hV₀ hV hcap).1,
    fun _ ha => (curvature_refined ha hm hδ hV₀ hV hcap).2⟩

end Chord.AnalyticKernel.MeanBox
