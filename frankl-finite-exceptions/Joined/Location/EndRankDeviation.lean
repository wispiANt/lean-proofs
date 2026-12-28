module

public import Joined.Location.EndTailMoments
public import Joined.Location.SuffixRankTail

@[expose] public section

namespace Window.Location

open Finset LastTools

theorem prefix_rank_centered_second {L d b : ℕ} (hL : 0 < L) (hd : d ≤ L) (hb : b ≤ L) :
    let μ := (d:ℝ)/L*b
    smean (univ : Row L) d (fun X => ((prefixCount b X:ℝ)-μ)^2) ≤ μ := by
  intro μ
  let w := prefixCoeff L b
  have hw := prefix_coeff_centered hL hb
  have hd' : d ≤ (univ : Row L).card := by simpa using hd
  have hScore (X : Row L) (_ : X ⊆ univ) (hX : X.card = d) :
      ((prefixCount b X:ℝ)-μ)^2 = (∑ x ∈ X,w x)^2 := by
    have hh := score_prefix_coeff (m := b) (mem_slice.mpr hX)
    change (∑ x ∈ X,w x) = _ at hh
    rw [hh]
    unfold μ
    ring
  rw [smean_congr hScore,smean_sq' hd' hw,prefix_coeff_second_moment hL hb]
  by_cases h : d = 0
  · simp [h,μ,vfac]
  · have hdp := Nat.pos_of_ne_zero h
    have hD : (1:ℝ) ≤ d := by exact_mod_cast hdp
    have hR : (0:ℝ) < L := by exact_mod_cast hL
    have hFrac : 0 ≤ 1-(b:ℝ)/L := sub_nonneg.mpr ((div_le_one hR).2 (by exact_mod_cast hb))
    have he : vfac (univ : Row L) d ≤ (d:ℝ)/L := by
      by_cases hL₀ : L = 1
      · simp [hL₀,vfac]
      · have hp : (1:ℝ) < L := by exact_mod_cast (show 1 < L by omega)
        simp only [vfac,card_univ,Fintype.card_fin]
        rw [div_mul_eq_div_div]
        apply div_le_of_le_mul₀ (by linarith only [hp]) (by positivity)
        rw [show (d:ℝ)/L*((L:ℝ)-1) = (d:ℝ)*((L:ℝ)-1)/L by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hD]) (by positivity)) hR.le
    calc
      _ ≤ ((d:ℝ)/L)*((b:ℝ)*(1-(b:ℝ)/L)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ μ := by
        unfold μ
        nlinarith only [mul_nonneg (show 0 ≤ (d:ℝ)/L*b by positivity) (show 0 ≤ (b:ℝ)/L by positivity)]

theorem end_rank_band_exponent (s : ℝ) (hs : 1 ≤ s) :
    min ((s^(2/3:ℝ))^2/s) (s^(2/3:ℝ)) = s^(1/3:ℝ) := by
  have hP : 0 < s := zero_lt_one.trans_le hs
  have he : (s^(2/3:ℝ))^2/s = s^(1/3:ℝ) := by
    rw [← Real.rpow_mul_natCast hP.le]
    change s^((2/3:ℝ)*2)/s = s^(1/3:ℝ)
    rw [← Real.rpow_sub_one hP.ne']
    congr 1
    ring
  rw [he,min_eq_left (Real.rpow_le_rpow_of_exponent_le hs (by norm_num))]

end Window.Location
