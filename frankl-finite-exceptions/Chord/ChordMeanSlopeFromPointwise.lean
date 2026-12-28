module

public import Chord.ChordMeanBoundFromPointwise

@[expose] public section

/-! Convert the pointwise mean-slope certificate, with its affine
and centered corrections, into the corresponding level slope bound. -/

open MeasureTheory Set

namespace Chord.AnalyticKernel

theorem finiteChordLevel_meanSlope_bound_of_normalized_pointwise {d : ℕ} (hd : 0 < d)
    {m V L M direction β : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L)
    (A₀ A₁ : Bool → ℝ)
    (hPoint :
      let δ := chordLevelDeficit d m (V/(d : ℝ)) L
      let p : CurveParameters := (m,δ,V)
      ∀ (pos : Bool) (a : ℝ), 0 < a →
        let s := if pos then a else -a
        let j := curveJ m δ s
        let w := curveW d m V s
        0 ≤ direction*(j*kernelMomentMean m s/s-M-β*(w+j-1/2)/(V*s))+
          curveAffineCorrection d p (A₀ pos) (A₁ pos) s) :
    0 ≤ direction*(-levelDifferential d L m V (1,0)-M) := by
  apply finiteChordLevel_meanSlope_bound_of_pointwise hd hm hV hL (β := -(β/V)) A₀ A₁
  intro δ p pos a ha
  have h := hPoint pos a ha
  let s := if pos then a else -a
  have hs : s ≠ 0 := by cases pos <;> simp [s,ha.ne']
  dsimp only [] at h ⊢
  convert h using 1
  field_simp [hs,hV.ne'] <;> ring

end Chord.AnalyticKernel
