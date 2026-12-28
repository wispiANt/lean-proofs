module

public import Chord.MeanSlopeScaleReduction

@[expose] public section

/-! Validity of the affine mean-slope correction coefficients on
the reference and extended strips. -/

open Set

namespace Chord.AnalyticKernel

noncomputable def lowerMeanCorrectionBeta (m δ : ℝ) : ℝ :=
  -(3714/10000)+(6375/10000)*δ+(1053/10000)*m

noncomputable def lowerMeanCorrectionBetaWide (m δ : ℝ) : ℝ :=
  if m ≤ 15/64 then lowerMeanCorrectionBeta m δ else 0

theorem lowerMeanCorrectionBeta_nonneg {m δ : ℝ} (hm : m ∈ Icc (0 : ℝ) (1/2))
    (hδ : (2-m)/3 ≤ δ) : 0 ≤ lowerMeanCorrectionBeta m δ := by
  have hm₁ := hm.2
  unfold lowerMeanCorrectionBeta
  linarith only [hm₁,hδ]

end Chord.AnalyticKernel
