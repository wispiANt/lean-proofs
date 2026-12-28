module

public import Chord.ChordClosingMeanGeometry
public import Chord.ChordMeanSlopeFromPointwise
public import Chord.MeanSlopeOriginModel
public import Chord.MeanSlopeCorrectionRanges

@[expose] public section

/-! The pointwise mean certificates imply the two level-slope
estimates in the exact ranges used by the closing argument. -/

open Set

namespace Chord.AnalyticKernel

noncomputable def chordMeanCertificateBeta (lower : Bool) (m δ : ℝ) : ℝ :=
  if lower then
    if (2-m)/3 ≤ δ then lowerMeanCorrectionBeta m δ else lowerMeanCorrectionBetaWide m δ
  else MeanSlopeOrigin.beta false m δ

def ChordMeanSlopePointwiseTests (d : ℕ) (lower : Bool) (m δ V : ℝ) : Prop :=
  let p : CurveParameters := (m,δ,V)
  let M := MeanSlopeOrigin.target lower m δ
  let direction : ℝ := if lower then 1 else -1
  let β := chordMeanCertificateBeta lower m δ
  ∀ (pos : Bool) (a : ℝ), 0 < a →
    let s := if pos then a else -a
    let j := curveJ m δ s
    let w := curveW d m V s
    0 ≤ direction*(j*kernelMomentMean m s/s-M-β*(w+j-1/2)/(V*s))+
      curveAffineCorrection d p (MeanSlopeOrigin.affineBase lower pos m)
        (MeanSlopeOrigin.affineSlope lower pos m) s

def ChordMeanSlopeRangeCertificates (d : ℕ) : Prop :=
  let h := (d : ℝ)⁻¹
  (∀ {m δ V : ℝ}, m ∈ Ioc 0 (1/2) → δ ∈ Icc (2/3-(2/5)*m) (109/100) →
    (1+δ)*(1-m) ≤ V → h*V ≤ m*(1-m) → h ≤ chordRangeMeanStep m →
      ChordMeanSlopePointwiseTests d true m δ V) ∧
  (∀ {m δ V : ℝ}, m ∈ Ioc 0 (1/2) → δ ∈ Icc ((2-m)/3) (28/25) →
    (196/100+δ)*(1-m-chordRangeWidth m) ≤ V →
    h*V ≤ chordRangeVarianceCap m → h ≤ chordRangeMeanStep m →
      ChordMeanSlopePointwiseTests d false m δ V)

theorem chordClosingMeanEstimates_of_range_certificates {d : ℕ} {L : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hCert : ChordMeanSlopeRangeCertificates d) :
    ChordClosingMeanEstimates d L := by
  let G (m V : ℝ) := chordLevelDeficit d m (V/(d : ℝ)) L
  refine ⟨?_,?_⟩
  · intro m V hm hG hF hCap hh
    change G m V ∈ Icc (2/3-(2/5)*m) (109/100) at hG
    have hV : 0 < V := (mul_pos (by linarith only [hG.1,hm.2]) (by linarith only [hm.2])).trans_le hF
    have h := finiteChordLevel_meanSlope_bound_of_normalized_pointwise (M := MeanSlopeOrigin.target true m (G m V))
      (direction := 1) (β := chordMeanCertificateBeta true m (G m V)) hd
      ⟨hm.1,hm.2.trans_lt (by norm_num)⟩ hV hL
      (fun pos => MeanSlopeOrigin.affineBase true pos m) (fun pos => MeanSlopeOrigin.affineSlope true pos m)
      (hCert.1 hm hG hF hCap hh)
    simp only [MeanSlopeOrigin.target,ite_true,one_mul] at h
    linarith only [h]
  · intro m V hm hG hF hCap hh
    change G m V ∈ Icc ((2-m)/3) (28/25) at hG
    have hW : chordRangeWidth m ≤ (73/1000 : ℝ) := by
      unfold chordRangeWidth
      split
      · rename_i hsmall
        linarith only [hsmall]
      · exact le_rfl
    have hV : 0 < V := (mul_pos (by linarith only [hG.1,hm.2])
      (by linarith only [hm.2,hW])).trans_le hF
    have h := finiteChordLevel_meanSlope_bound_of_normalized_pointwise (M := MeanSlopeOrigin.target false m (G m V))
      (direction := -1) (β := chordMeanCertificateBeta false m (G m V)) hd
      ⟨hm.1,hm.2.trans_lt (by norm_num)⟩ hV hL
      (fun pos => MeanSlopeOrigin.affineBase false pos m) (fun pos => MeanSlopeOrigin.affineSlope false pos m)
      (hCert.2 hm hG hF hCap hh)
    simp only [MeanSlopeOrigin.target,Bool.false_eq_true,ite_false,neg_one_mul] at h
    linarith only [h]

end Chord.AnalyticKernel
