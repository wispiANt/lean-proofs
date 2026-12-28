module

public import Chord.ChordKernelRanges

@[expose] public section

open Set

namespace Chord

noncomputable def chordRangeWidth (m : ℝ) : ℝ := if m ≤ 7/64 then (33/50)*m else 73/1000

noncomputable def chordRangeVarianceCap (m : ℝ) : ℝ :=
  if m ≤ 27/64 then (m+chordRangeWidth m)*(1-m-chordRangeWidth m) else 1/4

noncomputable def chordRangeMeanStep (m : ℝ) : ℝ := if m ≤ 15/64 then (3/5)*m else 1/7

theorem chordRange_meanStep_of_start {u h m : ℝ} (hu : 5/3 ≤ u) (hh : h ∈ Icc 0 (1/7))
    (hm : u*h ≤ m) : h ≤ chordRangeMeanStep m := by
  unfold chordRangeMeanStep
  split
  · have h := mul_le_mul_of_nonneg_right hu hh.1
    linarith only [h,hm]
  · exact hh.2

theorem chordRange_lower_mean_geometry {u c f h δ₀ m : ℝ}
    (hu : 5/3 ≤ u) (hc : c ∈ Icc (91/100) (11/10)) (hf : f ∈ Icc 0 1)
    (hh : 0 < h) (hH : h ≤ 1/7) (hδ : 2/3 < δ₀)
    (hδSmall : c < 1 → 1 ≤ δ₀) (hfloor : 1+δ₀ ≤ u)
    (hm : m ∈ Icc (u*h) ((u+f*c)*h)) (hmhalf : m ≤ 1/2) :
    (1+δ₀)*(1-m) ≤ u*(1-u*h) ∧ h*(u*(1-u*h)) ≤ m*(1-m) ∧
      h ≤ chordRangeMeanStep m ∧ 2/3-(2/5)*m < δ₀-(m-u*h) := by
  have hx : 0 ≤ u*h := mul_nonneg (by linarith only [hu]) hh.le
  have hm₀ := hx.trans hm.1
  refine ⟨?_,?_,chordRange_meanStep_of_start hu ⟨hh.le,hH⟩ hm.1,?_⟩
  · calc
      _ ≤ (1+δ₀)*(1-u*h) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hm.1 1) (by linarith only [hδ])
      _ ≤ _ := mul_le_mul_of_nonneg_right hfloor (by linarith only [hm.1,hmhalf])
  · have h := mul_nonneg (sub_nonneg.mpr hm.1) (show 0 ≤ 1-m-u*h by
      linarith only [hm.1,hmhalf])
    nlinarith only [h]
  · by_cases hs : c < 1
    · have hce : f*c ≤ 1 := (mul_le_mul_of_nonneg_right hf.2
          (show 0 ≤ c by linarith only [hc.1])).trans (by simpa using hs.le)
      have hh' := mul_le_mul_of_nonneg_right hce hh.le
      nlinarith only [hm.2,hh',hH,hδSmall hs,hm₀]
    · have hce : (3/5)*(u+f*c) ≤ u := by
        have hcf := mul_le_mul_of_nonneg_right hf.2 (show 0 ≤ c by linarith only [hc.1])
        linarith only [hu,hcf,hc.2]
      have hh' := mul_le_mul_of_nonneg_right hce hh.le
      nlinarith only [hm.2,hh',hδ]

theorem chordRange_upper_mean_geometry {x y m : ℝ}
    (hm : m ∈ Icc x y) (hy : y ≤ 1/2)
    (hw : y-x ≤ (33/50)*x) (hc : y-x ≤ 73/1000) :
    y-m ≤ chordRangeWidth m ∧ y*(1-y) ≤ chordRangeVarianceCap m := by
  have hW : y-m ≤ chordRangeWidth m := by
    unfold chordRangeWidth
    split
    · linarith only [hw,hm.1]
    · linarith only [hc,hm.1]
  refine ⟨hW,?_⟩
  unfold chordRangeVarianceCap
  split
  · rename_i hsmall
    have huh : m+chordRangeWidth m ≤ 1/2 := by
      unfold chordRangeWidth
      split <;> linarith only [hsmall,‹_›]
    nlinarith only [mul_nonneg (show 0 ≤ m+chordRangeWidth m-y by linarith only [hW])
      (show 0 ≤ 1-(m+chordRangeWidth m)-y by linarith only [huh,hy])]
  · nlinarith only [sq_nonneg (y-1/2)]

end Chord
