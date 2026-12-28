module

public import Chord.ChordRatioEndpoints
public import Chord.ChordRankGeometry
public import Chord.FractionalQuotaVariance

@[expose] public section

/-! At a star–chord tie, the endpoints of the variance interval are
ordered as required by the two-endpoint tilt comparison. -/

open Set

namespace Chord

theorem quotaChordLevel_slope_ge_one_of_rank_ge {n k : ℕ} (hk : k < n) {f δ : ℝ}
    (hf : f ∈ Ioo 0 1) (hδ : δ ∈ Ioc 0 1)
    (hx : (k : ℝ)+f+δ ∈ Ioo 0 ((n+1 : ℕ) : ℝ))
    (hP : binCDF (n+1) k (((k : ℝ)+δ)/(n+1 : ℕ)) ≤ quotaChordLevel hk (Ioo_subset_Ico_self hf) ((k : ℝ)+f+δ)) :
    let p := quotaChordLevel hk (Ioo_subset_Ico_self hf) ((k : ℝ)+f+δ)
    1 ≤ binQuantile (show k+1 < n+1 by omega) p-binQuantile (show k < n+1 by omega) p := by
  intro p
  let d := n+1
  let z := (k : ℝ)+δ
  have hkd : k < d := by dsimp [d]; omega
  have hjd : k+1 < d := by dsimp [d]; omega
  let u := binQuantile hkd p
  let v := binQuantile hjd p
  obtain ⟨hp,hX⟩ := quotaChordLevel_spec hk (Ioo_subset_Ico_self hf) hx
  have hu := binQuantile_spec hkd hp
  change u ∈ Ioo 0 (d : ℝ) ∧ binCDF d k (u/(d : ℝ)) = p at hu
  have hz : z ∈ Icc 0 (d : ℝ) := by
    have h : ((k+1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h
    exact ⟨add_nonneg (Nat.cast_nonneg _) hδ.1.le,by dsimp [z]; linarith only [h,hδ.2]⟩
  have huz : u ≤ z := by
    by_contra! h
    have h' := binCDF_total_strictAntiOn hkd hz (Ioo_subset_Icc_self hu.1) h
    change binCDF d k (u/(d : ℝ)) < binCDF d k (z/(d : ℝ)) at h'
    rw [hu.2] at h'
    exact h'.not_ge hP
  rw [closedBinomialChord_eq hk f hp] at hX
  change (1-f)*u+f*v = (k : ℝ)+f+δ at hX
  have hX' : (1-f)*u+f*v = z+f := by dsimp [z]; linarith only [hX]
  change 1 ≤ v-u
  have he : f*(v-u-1) = z-u := by nlinarith only [hX']
  have hz' : 0 ≤ z-u := sub_nonneg.mpr huz
  rw [← he] at hz'
  linarith only [nonneg_of_mul_nonneg_right hz' hf.1]

theorem chordVarianceCap_le_adjacent_variance {n k : ℕ} (hk : k ≤ n)
    {m b f p : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ∈ Icc 0 1) (hδ₀ : 0 < (n+1 : ℕ)*m-b)
    (hmode : (k : ℝ)*(n+1 : ℕ) ≤ (n : ℝ)*((n+1 : ℕ)*m-f))
    (hfsmall : f*(1+1/(n+1 : ℕ)) ≤ 2*m)
    (hmatch : binCDF (n+1) k (m-f/(n+1 : ℕ)) ≤ p) :
    chordVarianceCap n k f m p ≤ (m-f/(n+1 : ℕ))*(1-(m-f/(n+1 : ℕ))) := by
  let d := n+1
  let x := (d : ℝ)*m
  let z := x-f
  let q := m-f/(d : ℝ)
  let T := binomialSlope n k m
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hx : x < (d : ℝ) := by simpa [x] using mul_lt_mul_of_pos_left hm₁ hd
  have hz : 0 < z := by dsimp [z,x]; linarith only [hδ₀,hb,Nat.cast_nonneg (α := ℝ) k]
  have hzx : z ≤ x := sub_le_self _ hf.1
  have hxq : x/(d : ℝ) = m := mul_div_cancel_left₀ _ hd.ne'
  have hzq : z/(d : ℝ) = q := by dsimp [z,q]; rw [sub_div,hxq]
  have hG := quotaGap_ge_interval_mul_slope hk hz hx hzx hmode
  change (x-z)*binomialSlope n k (x/(d : ℝ)) ≤
    binCDF d k (z/(d : ℝ))-binCDF d k (x/(d : ℝ)) at hG
  rw [hxq,hzq,show x-z = f by dsimp [z]; ring] at hG
  have hT : 0 < T := mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hm₀ _))
    (pow_pos (sub_pos.mpr hm₁) _)
  have hQ : f ≤ (p-binCDF d k m)/T :=
    (le_div_iff₀ hT).mpr (hG.trans (sub_le_sub_right hmatch _))
  apply (mul_le_mul_iff_of_pos_left hd).mp
  change (d : ℝ)*(m*(1-m)-(1-f)*(p-binCDF d k m)/((d : ℝ)*T)) ≤ (d : ℝ)*(q*(1-q))
  rw [mul_sub]
  rw [show (d : ℝ)*((1-f)*(p-binCDF d k m)/((d : ℝ)*T)) =
    (1-f)*((p-binCDF d k m)/T) by field_simp [hd.ne',hT.ne']]
  have hbnd := sub_le_sub_left (mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hf.2))
    ((d : ℝ)*(m*(1-m)))
  apply hbnd.trans
  have he : (d : ℝ)*(q*(1-q)) - ((d : ℝ)*(m*(1-m))-(1-f)*f) =
      f*(2*m-f*(1+1/(d : ℝ))) := by
    dsimp [q]
    field_simp [hd.ne']
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg hf.1 (sub_nonneg.mpr hfsmall)

end Chord
