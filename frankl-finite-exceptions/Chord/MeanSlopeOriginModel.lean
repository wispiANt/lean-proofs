module

public import Chord.KernelMKCertificates
public import Chord.KernelFirstMomentOriginError
public import Chord.LowerEOriginError
public import Chord.LowerEOriginModel

@[expose] public section

/-! The two mean-slope models at the common lower deficit endpoint
and at h = 0. -/

open Set

namespace Chord.AnalyticKernel.MeanSlopeOrigin

noncomputable def target (lower : Bool) (m δ : ℝ) : ℝ :=
  if lower then 458/1000-(23/100)*δ-(8/100)*m else 39/100-(2/100)*δ+(11/100)*m

noncomputable def beta (lower : Bool) (m δ : ℝ) : ℝ :=
  if lower then -3714/10000+(6375/10000)*δ+(1053/10000)*m
  else -4103/10000+(6169/10000)*δ+(2299/10000)*m

noncomputable def affineBase (lower pos : Bool) (m : ℝ) : ℝ :=
  if lower then
    if pos then (58-115*m)/10000 else (237-207*m)/10000
  else
    if pos then (187+1108*m)/10000 else (215+333*m)/10000

noncomputable def affineSlope (lower pos : Bool) (m : ℝ) : ℝ :=
  if lower then
    if pos then (238-377*m)/10000 else (160-126*m)/10000
  else
    if pos then (49+274*m)/10000 else 121/10000

end Chord.AnalyticKernel.MeanSlopeOrigin
