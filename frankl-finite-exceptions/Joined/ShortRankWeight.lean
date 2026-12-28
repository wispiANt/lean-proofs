module

public import Joined.RankWindowNumerics

@[expose] public section

open Finset Window

namespace WindowRanks

set_option maxHeartbeats 1300000 in
/-- An explicit uniform lower bound on the weights at local ranks.
This exposes the uniform constants of the finite §21.1 expansion. -/
theorem short_rank_weight_uniform {a : Parameters} (v : Split a) (η : ℝ)
    (hη : η ∈ Set.Ioc 0 1) (H : RankWindowNumbers v η)
    (hℓ : 0 ≤ v.ell) (hP : 4 / η ≤ v.P)
    (j : ℤ) (hj : |(j : ℝ)| ≤ 1 / v.H) :
    Real.exp (-(1 + 6 / η + 32 / η^2)) * v.W 0 ≤ v.W j := by
  let d := min (v.K : ℝ) v.g
  let P := v.P
  let N := ⌊P⌋₊
  have hP₀ : 0 < P := (div_pos (by norm_num : (0 : ℝ) < 4) hη.1).trans_le hP
  have hP₁ : 1 ≤ P := ((le_div_iff₀ hη.1).mpr (by linarith only [hη.2])).trans hP
  have hP₂ : 2 ≤ P := ((le_div_iff₀ hη.1).mpr (by linarith only [hη.2])).trans hP
  have hPP : P^2 = (v.K : ℝ) := Real.sq_sqrt (by positivity)
  have hK₀ : (0 : ℝ) < v.K := by
    exact_mod_cast H.K_large.trans_lt' (by decide : 0 < 8)
  have hG₀ : (0 : ℝ) < v.g := by
    exact_mod_cast H.g_large.trans_lt' (by decide : 0 < 8)
  have hd : 0 < d := lt_min hK₀ hG₀
  have hde : η * v.K ≤ d :=
    le_min (by simpa using mul_le_mul_of_nonneg_right hη.2 hK₀.le) H.relative_g
  have hH : 0 < v.H := by unfold Split.H; exact add_pos_of_nonneg_of_pos hℓ (one_div_pos.mpr hP₀)
  have hAbs : |(j : ℝ)| ≤ P := by
    apply hj.trans
    apply (div_le_iff₀ hH).mpr
    unfold Split.H
    change 1 ≤ P * (v.ell + 1 / P)
    rw [mul_add, mul_one_div, div_self hP₀.ne']
    exact le_add_of_nonneg_left (mul_nonneg hP₀.le hℓ)
  have hjN : |j| ≤ (N : ℤ) := by
    have hh : (j.natAbs : ℝ) ≤ P := by rw [Nat.cast_natAbs, Int.cast_abs]; exact hAbs
    have hhN := Nat.le_floor hh
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hhN
  have hN : (N : ℝ) + 1 ≤ d / 2 := by
    have hfloor : (N : ℝ) ≤ P := Nat.floor_le hP₀.le
    have hv := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη.1).mp (show 4 / η ≤ P from hP)) hP₀.le
    rw [show P * η * P = η * P^2 by ring, hPP] at hv
    linarith only [hfloor, hv, hP₁, hde]
  have hlog := finite_rank_expansion v H.width_le H.count_le d N hd
    ((min_le_left _ _).trans H.inside_gap) (min_le_left _ _) (min_le_right _ _)
    ((min_le_right _ _).trans H.outside_gap) hN j hjN
  let m := |(j : ℝ)|
  let A := 1 / ((v.m : ℝ) - v.K) + 1 / (v.g : ℝ) + 1 / (v.K : ℝ) +
    1 / ((v.N : ℝ) - v.g)
  have hm₀ : 0 ≤ m := abs_nonneg _
  have hmk : m ≤ (v.K : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hP₁ hP₀.le
    nlinarith only [h, hPP, hAbs]
  have hm₂ : m^2 ≤ (v.K : ℝ) := (pow_le_pow_left₀ hm₀ hAbs _).trans_eq hPP
  have hmplus : (m + 1)^2 ≤ 4 * (v.K : ℝ) := by
    have h := pow_le_pow_left₀ (add_nonneg hm₀ (by norm_num)) (show m + 1 ≤ 2 * P by
      linarith only [hAbs, hP₁]) 2
    nlinarith only [h, hPP]
  have hAe : A ≤ 4 / d := by
    have hb (x : ℝ) (hx : d ≤ x) : 1 / x ≤ 1 / d := one_div_le_one_div_of_le hd hx
    unfold A
    calc
      _ ≤ 1/d + 1/d + 1/d + 1/d := by
        exact add_le_add (add_le_add (add_le_add (hb _ ((min_le_left _ _).trans H.inside_gap))
          (hb _ (min_le_right _ _))) (hb _ (min_le_left _ _)))
          (hb _ ((min_le_right _ _).trans H.outside_gap))
      _ = _ := by ring
  have hKd : (v.K : ℝ) / d ≤ 1 / η := by
    exact (div_le_div_iff₀ hd hη.1).mpr (by linarith only [hde])
  have hAquad : A * (j : ℝ)^2 / 2 ≤ 2 / η := by
    calc
      _ ≤ (4 / d) * (j : ℝ)^2 / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAe (sq_nonneg _)) (by norm_num)
      _ ≤ (4 / d) * (v.K : ℝ) / 2 := by
        have hm₂' : (j : ℝ)^2 ≤ v.K := by simpa only [m, sq_abs] using hm₂
        gcongr
      _ = 2 * ((v.K : ℝ) / d) := by ring
      _ ≤ _ := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hKd (by norm_num : (0 : ℝ) ≤ 2)
  have hErr : m * (4 / d + 8 / d^2 * (m + 1)^2) ≤ 4 / η + 32 / η^2 := by
    have hb : 0 ≤ 4 / d + 8 / d^2 * (m + 1)^2 := by positivity
    calc
      _ ≤ (v.K : ℝ) * (4 / d + 8 / d^2 * (m + 1)^2) := mul_le_mul_of_nonneg_right hmk hb
      _ ≤ (v.K : ℝ) * (4 / d + 8 / d^2 * (4 * (v.K : ℝ))) := by gcongr
      _ = 4 * ((v.K : ℝ) / d) + 32 * ((v.K : ℝ) / d)^2 := by ring
      _ ≤ _ := by
        have hh := pow_le_pow_left₀ (show 0 ≤ (v.K : ℝ) / d by positivity) hKd 2
        rw [one_div_pow] at hh
        have hsum := add_le_add (mul_le_mul_of_nonneg_left hKd (by norm_num : (0 : ℝ) ≤ 4))
          (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 32))
        simpa only [mul_one_div] using hsum
  have heAbs : v.ell * m ≤ 1 := by
    have hEh : v.ell ≤ v.H := by
      unfold Split.H
      exact le_add_of_nonneg_right (one_div_nonneg.mpr hP₀.le)
    have hh := (le_div_iff₀ hH).mp hj
    have hmon := mul_le_mul_of_nonneg_right hEh hm₀
    nlinarith only [hmon, hh]
  have heLower : -(1 : ℝ) ≤ v.ell * j := by
    have hh := mul_le_mul_of_nonneg_left (neg_abs_le (j : ℝ)) hℓ
    nlinarith only [heAbs, hh]
  change |Real.log (v.W j / v.W 0) - v.ell * j + A * (j : ℝ)^2 / 2| ≤ _ at hlog
  have hh := (abs_le.mp hlog).1
  have low : -(1 + 6 / η + 32 / η^2) ≤ Real.log (v.W j / v.W 0) := by
    linarith only [hh, heLower, hAquad, hErr, show 6 / η = 2 / η + 4 / η by ring]
  have hne (j' : ℤ) (hj' : |j'| ≤ (N : ℤ)) : (v.rank j').Nonempty := by
    have hjr : |(j' : ℝ)| ≤ N := by exact_mod_cast hj'
    obtain ⟨hL, hR⟩ := abs_le.mp hjr
    apply rank_nonempty_of_bounds H.width_le H.count_le
    · exact_mod_cast (show (0 : ℝ) ≤ v.K + j' by linarith only [hL, hN, min_le_left (v.K : ℝ) (v.g : ℝ), hK₀])
    · exact_mod_cast (show (v.K : ℝ) + j' ≤ v.m by linarith only [hR, hN, min_le_left (v.K : ℝ) (v.g : ℝ), H.inside_gap, hK₀])
    · exact_mod_cast (show (0 : ℝ) ≤ v.g - (j' : ℝ) by linarith only [hR, hN, min_le_right (v.K : ℝ) (v.g : ℝ), hG₀])
    · exact_mod_cast (show (v.g : ℝ) - j' ≤ v.N by linarith only [hL, hN, min_le_right (v.K : ℝ) (v.g : ℝ), H.outside_gap, hG₀])
  have hW₀ := rank_weight_pos (hne 0 (by simp))
  have hWj := rank_weight_pos (hne j hjN)
  have hExp := Real.exp_le_exp.mpr low
  rw [Real.exp_log (div_pos hWj hW₀)] at hExp
  exact (le_div_iff₀ hW₀).mp hExp

end WindowRanks
