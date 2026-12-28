module

public import Chord.ChordKernelRangeEndpoints
public import Chord.ChordMeanUpperRange
public import Chord.ChordMeanSlopeNonneg

@[expose] public section

/-! The upper-quantile mean range on the finite level curve, using
the estimate of Lemma 10(m2) only when its range applies. -/

open Set

namespace Chord.AnalyticKernel

theorem finiteChordLevel_upperMean_range {d : ℕ} (hd : 0 < d)
    {u v x L δ₁ : ℝ} (hL : 0 < L) (hu : 5/3 ≤ u)
    (hv : 2+δ₁ ≤ v) (hδ : 2/3 < δ₁) :
    let h := (d : ℝ)⁻¹
    let Y := v*h
    let V := v*(1-Y)
    let G (m : ℝ) := chordLevelDeficit d m (V/(d : ℝ)) L
    let S (m : ℝ) := -levelDifferential d L m V (1,0)
    h ≤ 1/7 → u*h ≤ x → x ≤ Y → Y ≤ 1/2 →
    Y-x ≤ (33/50)*x → Y-x ≤ 73/1000 →
    δ₁+(445/1000)*(Y-x) ≤ 138/125 → G Y = δ₁ →
    (∀ m ∈ Icc x Y, G m ∈ Icc ((2-m)/3) (28/25) →
      (196/100+G m)*(1-m-chordRangeWidth m) ≤ V →
      h*V ≤ chordRangeVarianceCap m → h ≤ chordRangeMeanStep m →
      S m ≤ 39/100-(2/100)*G m+(11/100)*m) →
    ∀ m ∈ Icc x Y, min δ₁ 1 ≤ G m ∧ G m ≤ δ₁+(445/1000)*(Y-m) ∧
      S m ≤ 39/100-(2/100)*min δ₁ 1+(11/100)*m := by
  intro h Y V G S hh hx₀ hxY hY hw hc hcap hstart hSlope
  let F (t : ℝ) := G (Y-t)
  let D (t : ℝ) := S (Y-t)
  let c := min δ₁ 1
  have hh₀ : 0 < h := inv_pos.mpr (Nat.cast_pos.mpr hd)
  have hx : 0 < x := (mul_pos (by linarith only [hu]) hh₀).trans_le hx₀
  have hV : 0 < V := mul_pos (by linarith only [hv,hδ]) (by linarith only [hY])
  have hc₀ : 2/3 < c := lt_min hδ (by norm_num)
  have hSeg (t : ℝ) (ht : t ∈ Icc 0 (Y-x)) : Y-t ∈ Icc x Y :=
    ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have hm (m : ℝ) (ht : m ∈ Icc x Y) : m ∈ Ioo (0 : ℝ) 1 :=
    ⟨hx.trans_le ht.1,by linarith only [ht.2,hY]⟩
  have hD (t : ℝ) (ht : t ∈ Icc 0 (Y-x)) : HasDerivAt F (D t) t := by
    have hh := (hasStrictFDerivAt_finiteChordLevel hd (hm _ (hSeg t ht)) hV hL).hasFDerivAt
    have hi : HasDerivAt (fun r : ℝ => (Y-r,V)) (-1,0) t :=
      ((hasDerivAt_id t).const_sub Y).prodMk (hasDerivAt_const t V)
    have he : ((-1,0) : ℝ × ℝ) = -(1,0) := by ext <;> simp
    have h := hh.comp_hasDerivAt t hi
    change HasDerivAt F (levelDifferential d L (Y-t) V (-1,0)) t at h
    rw [he,map_neg] at h
    exact h
  have hBound (m : ℝ) (ht : m ∈ Icc x Y) (hlo : c ≤ G m)
      (hhi : G m ≤ δ₁+(445/1000)*(Y-m)) :
      S m ≤ 39/100-(2/100)*G m+(11/100)*m := by
    have ⟨hw₁,hν⟩ := chordRange_upper_mean_geometry ht hY hw hc
    have hM : 0 ≤ m := hx.le.trans ht.1
    have hG : 0 ≤ G m := by linarith only [hc₀,hlo]
    have hGeo := chordRange_upper_variance_floor hY hG hv hw₁
      (by linarith only [hc,ht.1]) hhi
    have hh' := chordRange_meanStep_of_start hu ⟨hh₀.le,hh⟩ (hx₀.trans ht.1)
    apply hSlope m ht _ hGeo _ hh'
    · refine ⟨by linarith only [hc₀,hlo,hM],?_⟩
      linarith only [hhi,hcap,ht.1]
    · convert hν using 1
      unfold V Y
      ring
  have hFstart : F 0 = δ₁ := by simpa only [F,sub_zero] using hstart
  have hpos (t : ℝ) (ht : t ∈ Icc 0 (Y-x)) (hF : F t ∈ Icc 0 c) : 0 ≤ D t :=
    finiteChordLevel_meanSlope_nonneg hd (hm _ (hSeg t ht)) hV hL
      ⟨hF.1,hF.2.trans (min_le_right _ _)⟩
  have hSlopeCap (t : ℝ) (ht : t ∈ Icc 0 (Y-x)) (hlo : c ≤ F t)
      (he : F t = δ₁+(445/1000)*t) : D t < 445/1000 := by
    have hhi : G (Y-t) ≤ δ₁+(445/1000)*(Y-(Y-t)) := by simpa only [sub_sub_cancel] using he.le
    have hb := hBound (Y-t) (hSeg t ht) hlo hhi
    change D t ≤ _ at hb
    have hmv := (hSeg t ht).2.trans hY
    linarith only [hb,hlo,hc₀,hmv]
  have hR := chord_mean_upper_segment hD hFstart (show 0 < c by linarith only [hc₀])
    (min_le_left δ₁ 1) hpos hSlopeCap
  intro m ht
  have hT : Y-m ∈ Icc 0 (Y-x) := ⟨sub_nonneg.mpr ht.2,sub_le_sub_left ht.1 Y⟩
  have h := hR (Y-m) hT
  simp only [F,sub_sub_cancel] at h
  exact ⟨h.1,h.2,by linarith only [hBound m ht h.1 h.2,h.1]⟩

end Chord.AnalyticKernel
