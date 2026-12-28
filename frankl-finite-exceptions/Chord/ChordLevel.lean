module

public import Chord.ChordEnvelope
public import Chord.StarLocalPersistence

@[expose] public section

/-! The quota chord has a unique level at each interior total mean.
Its level is bounded by the two adjacent binomial probabilities
evaluated at the same deficit. -/

open Set Filter unitInterval
open scoped Topology

namespace Chord

private theorem closedBinQuantile_at_zero {d k : ℕ} (hk : k < d) :
    closedBinQuantile hk 0 = d := by
  apply (binCDF_total_strictAntiOn hk).injOn (closedBinQuantile_mem hk 0)
    ⟨Nat.cast_nonneg d,le_rfl⟩
  dsimp only
  rw [binCDF_closedBinQuantile,div_self (Nat.cast_ne_zero.mpr (by omega)),binCDF_at_one hk]
  rfl

private theorem closedBinQuantile_at_one {d k : ℕ} (hk : k < d) :
    closedBinQuantile hk 1 = 0 := by
  apply (binCDF_total_strictAntiOn hk).injOn (closedBinQuantile_mem hk 1)
    ⟨le_rfl,Nat.cast_nonneg d⟩
  dsimp only
  rw [binCDF_closedBinQuantile,zero_div,binCDF_at_zero]
  rfl

theorem closedBinomialChord_at_zero {n k : ℕ} (hk : k < n) (f : ℝ) :
    closedBinomialChord hk f 0 = (n+1 : ℕ) := by
  unfold closedBinomialChord
  have h : Set.projIcc 0 1 zero_le_one (0 : ℝ) = (0 : I) := by
    exact Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem _ ⟨le_rfl,zero_le_one⟩))
  rw [h,closedBinQuantile_at_zero,closedBinQuantile_at_zero]
  ring

theorem closedBinomialChord_at_one {n k : ℕ} (hk : k < n) (f : ℝ) :
    closedBinomialChord hk f 1 = 0 := by
  unfold closedBinomialChord
  have h : Set.projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := by
    exact Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem _ ⟨zero_le_one,le_rfl⟩))
  rw [h,closedBinQuantile_at_one,closedBinQuantile_at_one,mul_zero,mul_zero,add_zero]

theorem closedBinomialChord_strictAntiOn {n k : ℕ} (hk : k < n) {f : ℝ} (hf : f ∈ Ico 0 1) :
    StrictAntiOn (closedBinomialChord hk f) (Icc 0 1) := by
  intro p hp q hq hpq
  unfold closedBinomialChord
  have h : Set.projIcc 0 1 zero_le_one p < Set.projIcc 0 1 zero_le_one q := by
    rw [Set.projIcc_of_mem _ hp,Set.projIcc_of_mem _ hq]
    exact hpq
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (closedBinQuantile_strictAnti _ h) (sub_pos.mpr hf.2))
    (mul_le_mul_of_nonneg_left (closedBinQuantile_strictAnti _ h).le hf.1)

theorem exists_quotaChordLevel {n k : ℕ} (hk : k < n) {f x : ℝ}
    (_hf : f ∈ Ico 0 1) (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) :
    ∃ p ∈ Ioo (0 : ℝ) 1, closedBinomialChord hk f p = x := by
  have hi := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 from zero_le_one)
    (continuous_closedBinomialChord hk f).continuousOn
  have hx' : x ∈ Icc (closedBinomialChord hk f 1) (closedBinomialChord hk f 0) := by
    rw [closedBinomialChord_at_one,closedBinomialChord_at_zero]
    exact Ioo_subset_Icc_self hx
  obtain ⟨p,hp,h⟩ := hi hx'
  refine ⟨p,⟨hp.1.lt_of_ne ?_,hp.2.lt_of_ne ?_⟩,h⟩
  · intro he
    rw [← he,closedBinomialChord_at_zero] at h
    exact hx.2.ne' h
  · intro he
    rw [he,closedBinomialChord_at_one] at h
    exact hx.1.ne' h.symm

noncomputable def quotaChordLevel {n k : ℕ} (hk : k < n) {f : ℝ} (hf : f ∈ Ico 0 1) (x : ℝ) : ℝ :=
  if hx : x ∈ Ioo (0 : ℝ) ((n+1 : ℕ) : ℝ) then (exists_quotaChordLevel hk hf hx).choose else 0

theorem quotaChordLevel_spec {n k : ℕ} (hk : k < n) {f : ℝ} (hf : f ∈ Ico 0 1)
    {x : ℝ} (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) :
    quotaChordLevel hk hf x ∈ Ioo 0 1 ∧
      closedBinomialChord hk f (quotaChordLevel hk hf x) = x := by
  rw [quotaChordLevel,dite_eq_left hx]
  exact (exists_quotaChordLevel hk hf hx).choose_spec

theorem quotaChordLevel_le_of_adjacent {n k : ℕ} (hk : k < n) {f x : ℝ} (hf : f ∈ Ico 0 1)
    (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) {u v : ℝ}
    (hu : u ∈ Icc 0 ((n+1 : ℕ) : ℝ)) (hv : v ∈ Icc 0 ((n+1 : ℕ) : ℝ))
    (hlin : (1-f)*u+f*v = x) :
    quotaChordLevel hk hf x ≤ max (binCDF (n+1) k (u/(n+1 : ℕ)))
      (binCDF (n+1) (k+1) (v/(n+1 : ℕ))) := by
  let p := quotaChordLevel hk hf x
  obtain ⟨hp,hpX⟩ := quotaChordLevel_spec hk hf hx
  have hkd : k < n+1 := by omega
  have hjd : k+1 < n+1 := by omega
  by_contra! h
  have hu' : binQuantile hkd p < u := by
    by_contra! hq
    have hh := (binCDF_total_strictAntiOn hkd).antitoneOn hu
      (Ioo_subset_Icc_self (binQuantile_spec hkd hp).1) hq
    rw [(binQuantile_spec hkd hp).2] at hh
    exact ((le_max_left _ _).trans_lt h).not_ge hh
  have hv' : binQuantile hjd p < v := by
    by_contra! hq
    have hh := (binCDF_total_strictAntiOn hjd).antitoneOn hv
      (Ioo_subset_Icc_self (binQuantile_spec hjd hp).1) hq
    rw [(binQuantile_spec hjd hp).2] at hh
    exact ((le_max_right _ _).trans_lt h).not_ge hh
  have h' := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu' (sub_pos.mpr hf.2))
    (mul_le_mul_of_nonneg_left hv'.le hf.1)
  rw [hlin] at h'
  have he : closedBinomialChord hk f p = x := hpX
  rw [closedBinomialChord_eq hk f hp] at he
  exact h'.ne he

theorem quotaChordLevel_lt_star_of_small_deficit {n k : ℕ} (hk : k < n) (hk₀ : 0 < k)
    {f δ : ℝ} (hf : f ∈ Ico 0 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 2/3)
    (hx : (k : ℝ)+f+δ ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) :
    quotaChordLevel hk hf ((k : ℝ)+f+δ) < quotaStar (n+1) k δ := by
  have hu : (k : ℝ)+δ ∈ Icc 0 ((n+1 : ℕ) : ℝ) := by
    refine ⟨by positivity,?_⟩
    have h : (k : ℝ)+1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast (show k+1 ≤ n+1 by omega)
    linarith only [h,hδ₁]
  have hv : ((k+1 : ℕ) : ℝ)+δ ∈ Icc 0 ((n+1 : ℕ) : ℝ) := by
    refine ⟨by positivity,?_⟩
    have h : ((k+1 : ℕ) : ℝ)+1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast (show k+1+1 ≤ n+1 by omega)
    linarith only [h,hδ₁]
  have hlin : (1-f)*((k : ℝ)+δ)+f*(((k+1 : ℕ) : ℝ)+δ) = (k : ℝ)+f+δ := by push_cast; ring
  have hq := quotaChordLevel_le_of_adjacent hk hf hx hu hv hlin
  have h := max_lt
    (binCDF_rank_small_deficit hk₀ hk.le hδ₀ hδ₁)
    (binCDF_rank_small_deficit (Nat.succ_pos k) (show k+1 ≤ n by omega) hδ₀ hδ₁)
  have hS := le_quotaStar (d := n+1) (Nat.zero_le k) δ
  simp only [Nat.cast_zero,zero_add] at hS
  exact hq.trans_lt (h.trans_le hS)

theorem continuousAt_quotaChordLevel {n k : ℕ} (hk : k < n) {f : ℝ} (hf : f ∈ Ico 0 1)
    {x : ℝ} (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) :
    ContinuousAt (quotaChordLevel hk hf) x := by
  let p := quotaChordLevel hk hf x
  let X := closedBinomialChord hk f
  obtain ⟨hp,hX⟩ := quotaChordLevel_spec hk hf hx
  have hanti := closedBinomialChord_strictAntiOn hk hf
  rw [ContinuousAt,tendsto_order]
  constructor
  · intro a ha
    obtain ⟨l,hl⟩ := exists_between (show max a 0 < p from max_lt ha hp.1)
    have hlD : l ∈ Icc (0 : ℝ) 1 := ⟨(le_max_right a 0).trans hl.1.le,hl.2.le.trans hp.2.le⟩
    have hupper : x < X l := hX ▸ hanti hlD (Ioo_subset_Icc_self hp) hl.2
    filter_upwards [isOpen_Ioo.mem_nhds hx, Iio_mem_nhds hupper] with t ht hu
    obtain ⟨htp,hXt⟩ := quotaChordLevel_spec hk hf ht
    have hh : l < quotaChordLevel hk hf t := by
      by_contra! h
      have he := hanti.antitoneOn (Ioo_subset_Icc_self htp) hlD h
      change X l ≤ X (quotaChordLevel hk hf t) at he
      rw [show X (quotaChordLevel hk hf t) = t from hXt] at he
      exact hu.not_ge he
    exact ((le_max_left a 0).trans_lt hl.1).trans hh
  · intro a ha
    obtain ⟨u,hu⟩ := exists_between (show p < min a 1 from lt_min ha hp.2)
    have huD : u ∈ Icc (0 : ℝ) 1 := ⟨hp.1.le.trans hu.1.le,hu.2.le.trans (min_le_right a 1)⟩
    have hlower : X u < x := hX ▸ hanti (Ioo_subset_Icc_self hp) huD hu.1
    filter_upwards [isOpen_Ioo.mem_nhds hx, Ioi_mem_nhds hlower] with t ht hu'
    obtain ⟨htp,hXt⟩ := quotaChordLevel_spec hk hf ht
    have hh : quotaChordLevel hk hf t < u := by
      by_contra! h
      have he := hanti.antitoneOn huD (Ioo_subset_Icc_self htp) h
      change X (quotaChordLevel hk hf t) ≤ X u at he
      rw [show X (quotaChordLevel hk hf t) = t from hXt] at he
      exact hu'.not_ge he
    exact hh.trans (hu.2.trans_le (min_le_left a 1))

end Chord
