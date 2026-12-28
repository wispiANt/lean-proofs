module

public import Chord.PoissonUnit
public import Chord.ChordQuantile
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Inversion of the Poisson lower tails, and convergence of the
finite binomial quantiles at a fixed rank. -/

open Filter Set
open scoped Topology

namespace Chord

theorem tendsto_poisCDF_zero (k : ℕ) : Tendsto (poisCDF k) atTop (𝓝 0) := by
  have h (j : ℕ) : Tendsto (fun z : ℝ => Real.exp (-z)*(z^j/j.factorial)) atTop (𝓝 0) := by
    have he (z : ℝ) : z^j*Real.exp (-z)/(j.factorial : ℝ) =
        Real.exp (-z)*(z^j/(j.factorial : ℝ)) := by ring
    have hd : Tendsto (fun z : ℝ => z^j*Real.exp (-z)/(j.factorial : ℝ)) atTop (𝓝 0) := by
      simpa only [zero_div] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const
        (j.factorial : ℝ))
    exact hd.congr he
  have hsum := tendsto_finsetSum (Finset.range (k+1)) (fun j _ => h j)
  unfold poisCDF
  simp_rw [Finset.mul_sum]
  simpa only [Finset.sum_const_zero] using hsum

theorem exists_poisCDF_quantile (k : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ z > (0 : ℝ), poisCDF k z = p := by
  have h0 : poisCDF k 0 = 1 := by
    unfold poisCDF
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  obtain ⟨r,hr,hrp⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_poisCDF_zero k).eventually (Iio_mem_nhds hp.1))).exists
  have hc : Continuous (poisCDF k) := by unfold poisCDF; fun_prop
  have hi := intermediate_value_Icc' (show 0 ≤ r from hr.le) hc.continuousOn
  obtain ⟨z,hz,he⟩ := hi (show p ∈ Icc (poisCDF k r) (poisCDF k 0) by rw [h0]; exact ⟨hrp.le,hp.2.le⟩)
  apply Exists.intro z
  refine ⟨hz.1.lt_of_ne ?_,he⟩
  intro h
  have he' : poisCDF k 0 = p := by rw [h]; exact he
  exact hp.2.ne' (h0.symm.trans he')

noncomputable def poisQuantile (k : ℕ) (p : ℝ) : ℝ :=
  if hp : p ∈ Ioo 0 1 then (exists_poisCDF_quantile k hp).choose else 0

theorem poisQuantile_spec (k : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 < poisQuantile k p ∧ poisCDF k (poisQuantile k p) = p := by
  rw [poisQuantile,dite_eq_left hp]
  exact (exists_poisCDF_quantile k hp).choose_spec

theorem poisQuantile_strictAntiOn (k : ℕ) : StrictAntiOn (poisQuantile k) (Ioo 0 1) := by
  intro p hp q hq hpq
  have ha := poisQuantile_spec k hp
  have hb := poisQuantile_spec k hq
  by_contra! h
  have he := (poisCDF_strictAntiOn k).antitoneOn ha.1.le hb.1.le h
  rw [ha.2,hb.2] at he
  exact hpq.not_ge he

theorem continuousAt_poisQuantile (k : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ContinuousAt (poisQuantile k) p := by
  let z := poisQuantile k p
  have hz := (poisQuantile_spec k hp).1
  have he := (poisQuantile_spec k hp).2
  rw [ContinuousAt,tendsto_order]
  constructor
  · intro a ha
    obtain ⟨l,hl⟩ := exists_between (show max a 0 < z from max_lt ha hz)
    have hl₀ : 0 < l := (le_max_right a 0).trans_lt hl.1
    have hpF : p < poisCDF k l := he ▸ poisCDF_strictAntiOn k hl₀.le hz.le hl.2
    filter_upwards [isOpen_Ioo.mem_nhds hp, Iio_mem_nhds hpF] with q hq hqF
    have hspec := poisQuantile_spec k hq
    have hb : l < poisQuantile k q := by
      by_contra! h
      have hh := (poisCDF_strictAntiOn k).antitoneOn hspec.1.le hl₀.le h
      rw [hspec.2] at hh
      exact hqF.not_ge hh
    exact ((le_max_left a 0).trans_lt hl.1).trans hb
  · intro a ha
    obtain ⟨u,hu⟩ := exists_between ha
    have hu₀ : 0 < u := hz.trans hu.1
    have hpF : poisCDF k u < p := he ▸ poisCDF_strictAntiOn k hz.le hu₀.le hu.1
    filter_upwards [isOpen_Ioo.mem_nhds hp, Ioi_mem_nhds hpF] with q hq hqF
    have hspec := poisQuantile_spec k hq
    have hb : poisQuantile k q < u := by
      by_contra! h
      have hh := (poisCDF_strictAntiOn k).antitoneOn hu₀.le hspec.1.le h
      rw [hspec.2] at hh
      exact hqF.not_ge hh
    exact hb.trans hu.2

theorem tendsto_binQuantile_poisQuantile (k : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 1)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 p)) :
    Tendsto (fun d => if h : k < d then binQuantile h (q d) else 0)
      atTop (𝓝 (poisQuantile k p)) := by
  let z := poisQuantile k p
  have hz := (poisQuantile_spec k hp).1
  have he := (poisQuantile_spec k hp).2
  have hB (r : ℝ) : Tendsto (fun d : ℕ => binCDF d k (r/(d : ℝ))) atTop (𝓝 (poisCDF k r)) := by
    apply tendsto_binCDF _ k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hd : 0 < (d : ℝ)).ne']
  have hq' := hq.eventually (isOpen_Ioo.mem_nhds hp)
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨l,hl⟩ := exists_between (show max a 0 < z from max_lt ha hz)
    have hl₀ : 0 < l := (le_max_right a 0).trans_lt hl.1
    have hpF : p < poisCDF k l := he ▸ poisCDF_strictAntiOn k hl₀.le hz.le hl.2
    obtain ⟨N,hN⟩ := exists_nat_ge l
    filter_upwards [(hq.eventually_lt (hB l) hpF),hq',eventually_gt_atTop k,eventually_ge_atTop N]
      with d hd hqd hkd hdN
    rw [dite_eq_left hkd]
    have hspec := binQuantile_spec hkd hqd
    have hld : l ∈ Icc (0 : ℝ) (d : ℝ) := ⟨hl₀.le,hN.trans (Nat.cast_le.mpr hdN)⟩
    have hlq : l < binQuantile hkd (q d) := by
      by_contra! h
      have hh := (binCDF_total_strictAntiOn hkd).antitoneOn (Ioo_subset_Icc_self hspec.1) hld h
      rw [hspec.2] at hh
      exact hd.not_ge hh
    exact ((le_max_left a 0).trans_lt hl.1).trans hlq
  · intro a ha
    obtain ⟨u,hu⟩ := exists_between ha
    have hu₀ : 0 < u := hz.trans hu.1
    have hpF : poisCDF k u < p := he ▸ poisCDF_strictAntiOn k hz.le hu₀.le hu.1
    obtain ⟨N,hN⟩ := exists_nat_ge u
    filter_upwards [((hB u).eventually_lt hq hpF),hq',eventually_gt_atTop k,eventually_ge_atTop N]
      with d hd hqd hkd hdN
    rw [dite_eq_left hkd]
    have hspec := binQuantile_spec hkd hqd
    have hud : u ∈ Icc (0 : ℝ) (d : ℝ) := ⟨hu₀.le,hN.trans (Nat.cast_le.mpr hdN)⟩
    have hqu : binQuantile hkd (q d) < u := by
      by_contra! h
      have hh := (binCDF_total_strictAntiOn hkd).antitoneOn hud (Ioo_subset_Icc_self hspec.1) h
      rw [hspec.2] at hh
      exact hd.not_ge hh
    exact hqu.trans hu.2

end Chord
