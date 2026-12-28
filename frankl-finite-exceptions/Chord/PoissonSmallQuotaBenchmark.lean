module

import all Mathlib.Basic.Real.Basic
public import Chord.PoissonChordLevel

@[expose] public section

/-! Strict comparison of the two conditional candidates for a Poisson
quota in (0,1). -/

open Set

namespace Chord

theorem poisson_zero_candidate_above_deficit {c l b x : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (hb : 0 ≤ b) (hx : x = c*(b+l)) :
    Real.exp (-(x-b)) ≤ Vinf c l := by
  have h := le_ciSup (poisson_benchmark_bddAbove (zero_lt_one.trans_le hc) hl) 0
  have he : poisCDF 0 (c*((0 : ℝ)+l)) = Real.exp (-(c*l)) := by simp [poisCDF]
  change poisCDF 0 (c*((0 : ℝ)+l)) ≤ Vinf c l at h
  rw [he] at h
  apply le_trans _ h
  apply Real.exp_le_exp.mpr
  rw [hx,mul_add]
  linarith only [mul_le_mul_of_nonneg_right hc hb]

theorem poisson_small_quota_first_lt {c l b x H z : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (hb : b ∈ Ioo 0 1) (hz : 1 < z) (hx : x = c*(b+l)) (hx' : x = H+b*z) :
    Real.exp (-H)*Real.exp (-(z-1)) < Vinf c l := by
  rw [← Real.exp_add]
  have h := mul_pos (sub_pos.mpr hb.2) (sub_pos.mpr hz)
  have he : -H+-(z-1) < -(x-b) := by rw [hx']; nlinarith only [h]
  exact (Real.exp_lt_exp.mpr he).trans_le (poisson_zero_candidate_above_deficit hc hl hb.1.le hx)

theorem poisson_small_quota_second_lt {c l b x H z : ℝ} (hc : 1 ≤ c) (hl : 0 < l)
    (hb : b ∈ Ioo 0 1) (hH : 0 ≤ H) (hz : 1 < z)
    (hx : x = c*(b+l)) (hx' : x = H+b*z) :
    Real.exp (-H)*poisCDF 1 z < Vinf c l := by
  let q := Real.exp (-H)*poisCDF 1 z
  let a := H+z
  let lz := Real.log (1+z)
  have hz₀ := zero_lt_one.trans hz
  have hq₀ := (poisCDF_mem_Ioo 1 hz₀).1
  have hq : q ∈ Ioo 0 1 := ⟨mul_pos (Real.exp_pos _) hq₀,
    (mul_le_of_le_one_left hq₀.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH))).trans_lt
      (poisCDF_mem_Ioo 1 hz₀).2⟩
  have hqE : q = (1+z)*Real.exp (-a) := by
    simp only [q,poisCDF,Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial,
      pow_zero,pow_one,Nat.cast_one,div_one,zero_add,a,neg_add,Real.exp_add]
    ring
  have hlz : lz < z := by
    have ht := Real.add_one_lt_exp (ne_of_gt hz₀)
    have he : Real.exp lz = 1+z := Real.exp_log (by positivity)
    apply Real.exp_lt_exp.mp
    rw [he,add_comm]
    exact ht
  have hu : poisQuantile 0 q = a-lz := by
    apply poisQuantile_eq_of_cdf 0 hq (by dsimp [a]; linarith only [hH,hlz])
    have hLog : Real.exp lz = 1+z := Real.exp_log (by positivity)
    rw [hqE,show poisCDF 0 (a-lz) = Real.exp (-(a-lz)) by simp [poisCDF]]
    rw [show -(a-lz) = lz + -a by ring,Real.exp_add,hLog]
  have hv : a ≤ poisQuantile 1 q := by
    by_contra! h
    have ha : 0 < a := by dsimp [a]; linarith only [hH,hz]
    have hh := poisCDF_strictAntiOn 1 (mem_Ici.mpr (poisQuantile_spec 1 hq).1.le)
      (mem_Ici.mpr ha.le) h
    rw [(poisQuantile_spec 1 hq).2,hqE] at hh
    have he : poisCDF 1 a = (1+a)*Real.exp (-a) := by
      simp only [poisCDF,Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial,
        pow_zero,pow_one,Nat.cast_one,div_one,zero_add]
      ring
    rw [he] at hh
    exact hh.not_ge (mul_le_mul_of_nonneg_right (by dsimp [a]; linarith only [hH]) (Real.exp_pos _).le)
  have hqX : x < poissonChord 0 b q := by
    unfold poissonChord
    rw [hu]
    have he : x < (1-b)*(a-lz)+b*a := by
      rw [hx']
      dsimp only [a]
      nlinarith only [mul_pos (sub_pos.mpr hb.2) (sub_pos.mpr hlz)]
    exact he.trans_le (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hv hb.1.le))
  change q < Vinf c l
  by_contra! h
  have hs₀ : poisCDF 0 (c*((0 : ℝ)+l)) ≤ q :=
    (le_ciSup (poisson_benchmark_bddAbove (zero_lt_one.trans_le hc) hl) 0).trans h
  have hs₁ : poisCDF 1 (c*((1 : ℝ)+l)) ≤ q := by
    exact (le_ciSup (poisson_benchmark_bddAbove (zero_lt_one.trans_le hc) hl) 1).trans h
  have hinv (k : ℕ) (r : ℝ) (hr : 0 < r) (hh : poisCDF k r ≤ q) :
      poisQuantile k q ≤ r := by
    by_contra! he
    have hq' := poisQuantile_spec k hq
    have hstrict := poisCDF_strictAntiOn k (mem_Ici.mpr hr.le) (mem_Ici.mpr hq'.1.le) he
    rw [hq'.2] at hstrict
    exact hstrict.not_ge hh
  have hq₁ := hinv 0 (c*((0 : ℝ)+l)) (by positivity) hs₀
  have hq₂ := hinv 1 (c*((1 : ℝ)+l)) (by positivity) hs₁
  have hle := add_le_add (mul_le_mul_of_nonneg_left hq₁ (sub_nonneg.mpr hb.2.le))
    (mul_le_mul_of_nonneg_left hq₂ hb.1.le)
  have hline : (1-b)*(c*((0 : ℝ)+l))+b*(c*((1 : ℝ)+l)) = x := by rw [hx]; ring
  rw [hline] at hle
  exact hqX.not_ge hle

end Chord
