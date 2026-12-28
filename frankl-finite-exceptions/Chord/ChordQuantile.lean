module

public import Chord.TiltBinomial
public import Chord.ChordHazard
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

/-! Inversion of the binomial lower tails on the open probability interval. -/

open Filter Set
open scoped Topology

namespace Chord

theorem binCDF_total_strictAntiOn {d k : ℕ} (hk : k < d) :
    StrictAntiOn (fun z : ℝ => binCDF d k (z/d)) (Icc 0 (d : ℝ)) := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm (a : ℝ) (ha : a ∈ Icc 0 (d : ℝ)) : a/(d : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.1 hd.le, (div_le_one hd).mpr ha.2⟩
  exact fun x hx y hy hxy =>
    binCDF_strictAntiOn hk (hm x hx) (hm y hy) (div_lt_div_of_pos_right hxy hd)

theorem exists_binCDF_quantile {d k : ℕ} (hk : k < d) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ z ∈ Ioo 0 (d : ℝ), binCDF d k (z/d) = p := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  have hd : (0 : ℝ) < (n+1 : ℕ) := by positivity
  have hf : Continuous fun z : ℝ => binCDF (n+1) k (z/(n+1 : ℕ)) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((binCDF_hasDerivAt (show k ≤ n by omega) _).continuousAt.comp
        ((hasDerivAt_id z).div_const _).continuousAt)
  have hzero : binCDF (n+1) k ((0 : ℝ)/(n+1 : ℕ)) = 1 := by
    rw [zero_div,binCDF_at_zero]
  have hone : binCDF (n+1) k (((n+1 : ℕ) : ℝ)/(n+1 : ℕ)) = 0 := by
    rw [div_self hd.ne',binCDF_at_one hk]
  have hi := intermediate_value_Icc' hd.le hf.continuousOn
  have hp' : p ∈ Icc (binCDF (n+1) k (((n+1 : ℕ) : ℝ)/(n+1 : ℕ)))
      (binCDF (n+1) k ((0 : ℝ)/(n+1 : ℕ))) := by rw [hzero,hone]; exact Ioo_subset_Icc_self hp
  obtain ⟨z,hz,he⟩ := hi hp'
  change binCDF (n+1) k (z/(n+1 : ℕ)) = p at he
  refine ⟨z,⟨hz.1.lt_of_ne ?_, hz.2.lt_of_ne ?_⟩,he⟩
  · intro h
    have h' := he
    rw [← h,hzero] at h'
    linarith only [h', hp.2]
  · intro h
    have h' := he
    rw [h,hone] at h'
    linarith only [h', hp.1]

noncomputable def binQuantile {d k : ℕ} (hk : k < d) (p : ℝ) : ℝ :=
  if hp : p ∈ Ioo 0 1 then (exists_binCDF_quantile hk hp).choose else 0

theorem binQuantile_spec {d k : ℕ} (hk : k < d) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    binQuantile hk p ∈ Ioo 0 (d : ℝ) ∧ binCDF d k (binQuantile hk p / d) = p := by
  rw [binQuantile, dite_eq_left hp]
  exact (exists_binCDF_quantile hk hp).choose_spec

theorem binQuantile_strictAntiOn {d k : ℕ} (hk : k < d) :
    StrictAntiOn (binQuantile hk) (Ioo 0 1) := by
  intro p hp q hq hpq
  have ha := binQuantile_spec hk hp
  have hb := binQuantile_spec hk hq
  by_contra! h
  have he := (binCDF_total_strictAntiOn hk).antitoneOn
    (Ioo_subset_Icc_self ha.1) (Ioo_subset_Icc_self hb.1) h
  rw [ha.2,hb.2] at he
  exact hpq.not_ge he

theorem continuousAt_binQuantile {d k : ℕ} (hk : k < d) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ContinuousAt (binQuantile hk) p := by
  let z := binQuantile hk p
  let F (v : ℝ) := binCDF d k (v/d)
  have hz : z ∈ Ioo 0 (d : ℝ) := (binQuantile_spec hk hp).1
  have he : F z = p := (binQuantile_spec hk hp).2
  have hanti := binCDF_total_strictAntiOn hk
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨l,hl⟩ := exists_between (show max a 0 < z from max_lt ha hz.1)
    have hlD : l ∈ Icc 0 (d : ℝ) :=
      ⟨(le_max_right a 0).trans hl.1.le, hl.2.le.trans hz.2.le⟩
    have hpF : p < F l := he ▸ hanti hlD (Ioo_subset_Icc_self hz) hl.2
    filter_upwards [isOpen_Ioo.mem_nhds hp, Iio_mem_nhds hpF] with q hq hqF
    have hspec := binQuantile_spec hk hq
    have hbelow : l < binQuantile hk q := by
      by_contra! h
      have hb := hanti.antitoneOn (Ioo_subset_Icc_self hspec.1) hlD h
      exact (show q < F l from hqF).not_ge (show F l ≤ q by simpa only [F, hspec.2] using hb)
    exact (le_max_left a 0).trans_lt (hl.1.trans hbelow)
  · intro a ha
    obtain ⟨u,hu⟩ := exists_between (show z < min a (d : ℝ) from lt_min ha hz.2)
    have huD : u ∈ Icc 0 (d : ℝ) :=
      ⟨hz.1.le.trans hu.1.le, hu.2.le.trans (min_le_right a _)⟩
    have hpF : F u < p := he ▸ hanti (Ioo_subset_Icc_self hz) huD hu.1
    filter_upwards [isOpen_Ioo.mem_nhds hp, Ioi_mem_nhds hpF] with q hq hqF
    have hspec := binQuantile_spec hk hq
    have habove : binQuantile hk q < u := by
      by_contra! h
      have hb := hanti.antitoneOn huD (Ioo_subset_Icc_self hspec.1) h
      exact (show F u < q from hqF).not_ge (show q ≤ F u by simpa only [F, hspec.2] using hb)
    exact habove.trans (hu.2.trans_le (min_le_left a _))

theorem hasDerivAt_binQuantile {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    let hkd : k < n+1 := by omega
    HasDerivAt (binQuantile hkd) (-(1/quotaSlope n k (binQuantile hkd p))) p := by
  let hkd : k < n+1 := by omega
  let z := binQuantile hkd p
  have hz := (binQuantile_spec hkd hp).1
  have hs := quotaSlope_pos hk hz.1 hz.2
  have hd : HasDerivAt (fun x : ℝ => binCDF (n+1) k (x/(n+1 : ℕ))) (-quotaSlope n k z) z := by
    have hh := (hasDerivAt_quotaGap hk 0 z).const_sub 0
    simpa only [quotaGap, sub_sub_cancel] using hh
  have he : ∀ᶠ q in 𝓝 p, binCDF (n+1) k (binQuantile hkd q/(n+1 : ℕ)) = q :=
    (show ∀ᶠ q in 𝓝 p, q ∈ Ioo 0 1 from isOpen_Ioo.mem_nhds hp).mono
      fun q hq => (binQuantile_spec hkd hq).2
  have h := hd.of_local_left_inverse (continuousAt_binQuantile hkd hp) (neg_ne_zero.mpr hs.ne') he
  simpa only [inv_neg, one_div] using h

end Chord
