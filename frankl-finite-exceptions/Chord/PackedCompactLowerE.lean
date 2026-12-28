module

public import Chord.CertificatePolynomial
public import Chord.KernelECCompactCertificates
public import Chord.CompactKernelMoments
public import Chord.CompactMomentTaylor
public import Chord.LowerEOriginModel

@[expose] public section

/-! Compact lower-E numerator on the negative half-line in the first
general-mean band, where the cap is (.83cdot 2mu(1-.83cdot2mu)).
The kernel is scaled by both the mean complement and the exponential. -/

namespace Chord.AnalyticKernel

open Chord.Packing.PackedRationalRectangle

inductive CompactLowerEInput where
  | argument
  | mean
  | expNeg
  | moment
  | deficit

noncomputable def compactLowerENegativeInputs (a m δ : ℝ) : CompactLowerEInput → ℝ
  | .argument => a
  | .mean => m
  | .deficit => δ
  | .expNeg => Real.exp (-a)
  | .moment => dampedMoment 0 (m*a)

end Chord.AnalyticKernel
