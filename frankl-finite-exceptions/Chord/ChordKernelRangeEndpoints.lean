module

public import Chord.ChordKernelRangeGeometry

@[expose] public section

open Set

namespace Chord

theorem chordRange_upper_deficit_cap {u c f h δ₁ : ℝ}
    (hu : 5/3 ≤ u) (hc : c ∈ Icc (91/100) (11/10)) (hf : f ∈ Icc 0 1)
    (hh : 0 < h) (hH : h ≤ 1/7) (hδ : δ₁ ≤ 1+(1-f)*(c-1))
    (hcontact : 2*((u+f*c)*h) < f*(1+h)) (hw : (1-f)*c*h ≤ 73/1000) :
    δ₁+(445/1000)*((1-f)*c*h) ≤ 138/125 := by
  have hf' : 0 ≤ 1-f := sub_nonneg.mpr hf.2
  by_cases hs : c < 1
  · have hd : δ₁ ≤ 1 :=
      hδ.trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos hf' (sub_nonpos.mpr hs.le)])
    linarith only [hd,hw]
  · have hc₁ := le_of_not_gt hs
    have hh₀ : 0 < 1-h := by linarith only [hH]
    have hU : 5/3+f ≤ u+f*c := by
      nlinarith only [hu,mul_nonneg hf.1 (sub_nonneg.mpr hc₁)]
    have hfL : (10/3)*h ≤ f*(1-h) := by
      nlinarith only [hcontact,mul_le_mul_of_nonneg_right hU hh.le]
    have hmul := mul_le_mul_of_nonneg_right
      (show (1-f)*(1-h) ≤ (1-h)-(10/3)*h by linarith only [hfL])
      (show 0 ≤ 1/10+(979/2000)*h by positivity)
    have hquad : ((1-h)-(10/3)*h)*(1/10+(979/2000)*h) ≤ (104/1000)*(1-h) := by
      nlinarith only [sq_nonneg (h-961/25454)]
    have hline : (1-f)*(1/10+(979/2000)*h) ≤ 104/1000 :=
      (mul_le_mul_iff_of_pos_right hh₀).mp (by
        rw [mul_right_comm]
        exact hmul.trans hquad)
    have hc' := mul_le_mul_of_nonneg_right hc.2 hf'
    have hc'' := mul_le_mul_of_nonneg_right hc' hh.le
    nlinarith only [hδ,hline,hc',hc'']

theorem chordRange_upper_variance_floor {y m v δ₁ D : ℝ}
    (hy : y ≤ 1/2) (hD₀ : 0 ≤ D)
    (hv : 2+δ₁ ≤ v) (hw : y-m ≤ chordRangeWidth m)
    (hc : y-m ≤ 73/1000) (hD : D ≤ δ₁+(445/1000)*(y-m)) :
    (196/100+D)*(1-m-chordRangeWidth m) ≤ v*(1-y) := by
  have hG : 196/100+D ≤ v := by linarith only [hv,hc,hD]
  calc
    _ ≤ (196/100+D)*(1-y) :=
      mul_le_mul_of_nonneg_left (by linarith only [hw]) (by linarith only [hD₀])
    _ ≤ _ := mul_le_mul_of_nonneg_right hG (by linarith only [hy])

end Chord
