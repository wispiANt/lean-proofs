module

public import Chord.ChordKernelRangeGeometry
public import Chord.ChordMeanLowerRange
public import Chord.ChordVarianceRange
public import Chord.ChordLevelMeanSlope
public import Chord.ChordLowDeficitVarianceSign

@[expose] public section

/-! Carry the lower mean and variance range conditions along the
actual finite level curve. The pointwise estimates enter at the
first-contact barriers. -/

open Set

namespace Chord.AnalyticKernel

theorem finiteChordLevel_lowerMean_range {d : ℕ} (hd : 0 < d)
    {u c f L δ₀ : ℝ} (hL : 0 < L) (hu : 5/3 ≤ u)
    (hsmall : c < 1 → 1 ≤ δ₀) (hfloor : 1+δ₀ ≤ u)
    (hc : c ∈ Icc (91/100) (11/10)) (hf : f ∈ Icc 0 1)
    (hδ : δ₀ ∈ Ioc (2/3) (109/100)) :
    let h := (d : ℝ)⁻¹
    let V := u*(1-u*h)
    let U := u*h
    let X := (u+f*c)*h
    let G (m : ℝ) := chordLevelDeficit d m (V/(d : ℝ)) L
    let S (m : ℝ) := -levelDifferential d L m V (1,0)
    h ≤ 1/7 → X ≤ 1/2 → G U = δ₀ →
    (∀ m ∈ Icc U X, G m ∈ Icc (2/3-(2/5)*m) (109/100) →
      (1+G m)*(1-m) ≤ V → h*V ≤ m*(1-m) → h ≤ chordRangeMeanStep m →
      458/1000-(23/100)*G m-(8/100)*m ≤ S m) →
    ∀ m ∈ Icc U X, 2/3-(2/5)*m < G m ∧ G m ≤ δ₀ ∧ 0 < S m ∧ S m < 1 := by
  intro h V U X G S hh hX hstart hlower
  have hh₀ : 0 < h := inv_pos.mpr (Nat.cast_pos.mpr hd)
  have hU : 0 < U := mul_pos (by linarith only [hu]) hh₀
  have hUX : U ≤ X := by
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg hf.1 (by linarith only [hc.1]))) hh₀.le
  have hV : 0 < V := by
    apply mul_pos (by linarith only [hu])
    change 0 < 1-U
    linarith only [hX,hUX]
  have hm (m : ℝ) (ht : m ∈ Icc U X) : m ∈ Ioo (0 : ℝ) 1 :=
    ⟨hU.trans_le ht.1,by linarith only [ht.2,hX]⟩
  have hD (m : ℝ) (ht : m ∈ Icc U X) : HasDerivAt G (-S m) m := by
    rw [show -S m = levelDifferential d L m V (1,0) from neg_neg _]
    have h := (hasStrictFDerivAt_finiteChordLevel hd (hm m ht) hV hL).hasFDerivAt
    have hi : HasDerivAt (fun r : ℝ => (r,V)) (1,0) m :=
      (hasDerivAt_id m).prodMk (hasDerivAt_const m V)
    exact h.comp_hasDerivAt m hi
  have hgeo (m : ℝ) (ht : m ∈ Icc U X) :=
    chordRange_lower_mean_geometry hu hc hf hh₀ hh hδ.1 hsmall hfloor ht (ht.2.trans hX)
  have hSlope (m : ℝ) (ht : m ∈ Icc U X) (hg : G m ∈ Icc (2/3-(2/5)*m) δ₀) :
      458/1000-(23/100)*G m-(8/100)*m ≤ S m := by
    have ⟨hV₀,hν,hh',_⟩ := hgeo m ht
    exact hlower m ht ⟨hg.1,hg.2.trans hδ.2⟩
      ((mul_le_mul_of_nonneg_right (add_le_add_right hg.2 1) (by linarith only [ht.2,hX])).trans hV₀)
      hν hh'
  exact chord_mean_lower_segment hX hstart hD
    (fun m ht => (neg_lt_neg (finiteChordLevel_meanDerivative_gt_neg_one hd (hm m ht) hV hL)).trans_eq (neg_neg 1))
    hδ.2 (fun m ht => (hgeo m ht).2.2.2) hSlope

theorem finiteChordLevel_variance_range {d : ℕ} (hd : 0 < d)
    {m L u v : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) (hL : 0 < L) (hu : 5/6 ≤ u)
    (hcap : v/(d : ℝ) ≤ chordRangeVarianceCap m) :
    let G (t : ℝ) := chordLevelDeficit d m (t/(d : ℝ)) L
    let D (t : ℝ) := levelDifferential d L m t (0,1)
    (1+G u)*(1-m)+(109/100)*m^2 ≤ u → G v ≤ 138/125 →
    (∀ t ∈ Icc u v, G t ∈ Icc ((2-m)/3) (28/25) →
      (1+G t)*(1-m)+(109/100)*m^2 ≤ t → t/(d : ℝ) ≤ chordRangeVarianceCap m →
      t*D t ≤ (G t-(2-m)/3)/2+8/100) →
    ∀ t ∈ Icc u v, G t ≤ 28/25 ∧ (1+G t)*(1-m)+(109/100)*m^2 ≤ t ∧
      t/(d : ℝ) ≤ chordRangeVarianceCap m := by
  intro G D hleft hright hUpper t ht
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1,hm.2.trans (by norm_num)⟩
  have hu₀ : 0 < u := by linarith only [hu]
  have hCap (r : ℝ) (hr : r ∈ Icc u v) : r/(d : ℝ) ≤ chordRangeVarianceCap m :=
    (div_le_div_of_nonneg_right hr.2 (Nat.cast_nonneg d)).trans hcap
  have hD (r : ℝ) (hr : r ∈ Icc u v) : HasDerivAt G (D r) r := by
    have h := (hasStrictFDerivAt_finiteChordLevel hd hm' (hu₀.trans_le hr.1) hL).hasFDerivAt
    have hi : HasDerivAt (fun z : ℝ => (m,z)) (0,1) r :=
      (hasDerivAt_const r m).prodMk (hasDerivAt_id r)
    exact h.comp_hasDerivAt r hi
  obtain ⟨hG,hFloor⟩ := chord_variance_segment hu ⟨hm.1.le,hm.2.le⟩ hD hleft hright
    (fun r hr he => finiteChordLevel_varianceDerivative_pos hd hm (hu₀.trans_le hr.1) hL
      (by linarith only [he,hm.1]))
    (fun r hr he => (finiteChordLevel_varianceDerivative_neg hd hm (hu₀.trans_le hr.1) hL he.le).le)
    (fun r hr hG hF => by linarith only [hUpper r hr hG hF (hCap r hr),hG.2,hm.2])
    t ht
  exact ⟨hG,hFloor,hCap t ht⟩

end Chord.AnalyticKernel
