module

public import Chord.MeanBoxBand
public import Chord.ChordKernelFromCertificates
public import Chord.MeanBoxB0
public import Chord.MeanBoxB1
public import Chord.MeanBoxB2
public import Chord.MeanBoxB3
public import Chord.MeanBoxB4
public import Chord.MeanBoxB5
public import Chord.MeanBoxB6
public import Chord.MeanBoxB7

@[expose] public section

/-! The mean slope estimates for every d and L, with no slope table. -/

open Set

namespace Chord.AnalyticKernel.MeanBox

theorem checked0 : Checked 0 1792 low0 up0 :=
  checked_of band0 (by decide) (by decide) tests0P_eq tests0N_eq cover0P cover0N tails0P tails0N

theorem checked1 : Checked 1792 2816 low1 up1 :=
  checked_of band1 (by decide) (by decide) tests1P_eq tests1N_eq cover1P cover1N tails1P tails1N

theorem checked2 : Checked 2816 3840 low2 up2 :=
  checked_of band2 (by decide) (by decide) tests2P_eq tests2N_eq cover2P cover2N tails2P tails2N

theorem checked3 : Checked 3840 5376 low3 up3 :=
  checked_of band3 (by decide) (by decide) tests3P_eq tests3N_eq cover3P cover3N tails3P tails3N

theorem checked4 : Checked 5376 6912 low4 up4 :=
  checked_of band4 (by decide) (by decide) tests4P_eq tests4N_eq cover4P cover4N tails4P tails4N

theorem checked5 : Checked 6912 7424 low5 up5 :=
  checked_of band5 (by decide) (by decide) tests5P_eq tests5N_eq cover5P cover5N tails5P tails5N

theorem checked6 : Checked 7424 7936 low6 up6 :=
  checked_of band6 (by decide) (by decide) tests6P_eq tests6N_eq cover6P cover6N tails6P tails6N

theorem checked7 : Checked 7936 8192 low7 up7 :=
  checked_of band7 (by decide) (by decide) tests7P_eq tests7N_eq cover7P cover7N tails7P tails7N

theorem exists_checked {m : ℝ} (hm : m ∈ Ioc (0 : ℝ) (1/2)) :
    ∃ u v low up, Checked u v low up ∧ (u : ℝ)/16384 < m ∧ m ≤ (v : ℝ)/16384 := by
  rcases le_or_gt m ((1792 : ℕ)/16384 : ℝ) with h1 | h1
  · exact ⟨_,_,_,_,checked0,by push_cast; linarith [hm.1],h1⟩
  rcases le_or_gt m ((2816 : ℕ)/16384 : ℝ) with h2 | h2
  · exact ⟨_,_,_,_,checked1,h1,h2⟩
  rcases le_or_gt m ((3840 : ℕ)/16384 : ℝ) with h3 | h3
  · exact ⟨_,_,_,_,checked2,h2,h3⟩
  rcases le_or_gt m ((5376 : ℕ)/16384 : ℝ) with h4 | h4
  · exact ⟨_,_,_,_,checked3,h3,h4⟩
  rcases le_or_gt m ((6912 : ℕ)/16384 : ℝ) with h5 | h5
  · exact ⟨_,_,_,_,checked4,h4,h5⟩
  rcases le_or_gt m ((7424 : ℕ)/16384 : ℝ) with h6 | h6
  · exact ⟨_,_,_,_,checked5,h5,h6⟩
  rcases le_or_gt m ((7936 : ℕ)/16384 : ℝ) with h7 | h7
  · exact ⟨_,_,_,_,checked6,h6,h7⟩
  exact ⟨_,_,_,_,checked7,h7,by push_cast; linarith [hm.2]⟩

theorem chordClosingMeanEstimates {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L) : ChordClosingMeanEstimates d L := by
  constructor
  · intro m V hm hG hV hcap hs
    obtain ⟨u,v,low,up,C,hu,hv⟩ := exists_checked hm
    exact C.lower hd hL hm.1 hu hv hG hV hcap hs
  · intro m V hm hG hV hcap hs
    obtain ⟨u,v,low,up,C,hu,hv⟩ := exists_checked hm
    exact C.upper hd hL hm.1 hu hv hG hV hcap hs

end Chord.AnalyticKernel.MeanBox

namespace Chord.AnalyticKernel

/-- Only the curvature statement is left. -/
theorem chordKernelCondition_of_curvature (h : ∀ d ≥ 7, ChordVarianceRangeEstimates d) : ChordKernelCondition :=
  chordKernelCondition_of_range_certificates
    (fun d hd _ hL => MeanBox.chordClosingMeanEstimates (by omega : 0 < d) hL) h

end Chord.AnalyticKernel
