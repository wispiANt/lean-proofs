module

public import Many.Models
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


open Finset Real
namespace EF
variable {r : ℕ} {x y : ℝ}

-- Comparing the endpoint powers without differentiating the frequency polynomial.
theorem endpoint_ratio (hr : (6:ℝ) ≤ r) :
    250/27 < ((1-27/100/(r:ℝ))/(1-5/2/(r:ℝ)))^(r-1) := by
  have hn : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith)
  have rp : (0:ℝ) < r := by linarith
  let u : ℝ := 223/(200*r-277)
  have hd : (0:ℝ) < 200*r-277 := by linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : u < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  have e : (1+u)/(1-u) = (1-27/100/(r:ℝ))/(1-5/2/(r:ℝ)) := by
    rw [div_eq_div_iff (by linarith : 1-u ≠ 0)
      (sub_ne_zero.mpr (ne_of_gt ((div_lt_iff₀ rp).mpr (by linarith))))]
    unfold u
    field_simp
    ring
  have b := Real.sum_range_le_log_div hu hv 1
  rw [e] at b
  simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at b
  have ht : (223:ℝ)/100 ≤ ((r:ℝ)-1)* (2*u) := by
    unfold u
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hd]
    linarith
  have h : (250:ℝ)/27 < exp (223/100) := by
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 223/100) 9)
    norm_num [sum_range_succ,Nat.factorial]
  apply h.trans_le
  have h1 : 0 < 1-27/100/(r:ℝ) := sub_pos.mpr ((div_lt_iff₀ rp).mpr (by linarith))
  have h2 : 0 < 1-5/2/(r:ℝ) := sub_pos.mpr ((div_lt_iff₀ rp).mpr (by linarith))
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_pow,Nat.cast_sub hn,Nat.cast_one]
  exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

private theorem freq_bern (hr : 1 ≤ r) (hx : 0 < x) (hu : x < 1) (hy : y < 1)
    (h : (y-x)*(1-y) < x*((r:ℝ)-1)*(y-x)) :
    y*(1-y)^(r-1) < x*(1-x)^(r-1) := by
  have hp := sub_pos.mpr hy
  have b : -2 ≤ (y-x)/(1-y) := (le_div_iff₀ hp).mpr (by linarith)
  have e : 1+(y-x)/(1-y) = (1-x)/(1-y) := by field_simp; ring
  have hb := one_add_mul_le_pow b (r-1)
  rw [e,Nat.cast_sub hr,Nat.cast_one,div_pow] at hb
  have ht : y < x*(1+((r:ℝ)-1)*((y-x)/(1-y))) := by
    rw [mul_add,mul_one,← mul_div_assoc,← mul_div_assoc,← sub_lt_iff_lt_add',
      lt_div_iff₀ hp]
    simpa only [mul_assoc] using h
  have v := ht.trans_le (mul_le_mul_of_nonneg_left hb hx.le)
  rwa [← mul_div_assoc,lt_div_iff₀ (by positivity)] at v

theorem frequency_small (hr : (6:ℝ) ≤ r) (hy : y < 1/2) (hc : 5/2 ≤ (r:ℝ)*y)
    (hx : x < y) (hs : x*(1-x)^(r-1) ≤ y*(1-y)^(r-1)) :
    x < 27/100/(r:ℝ) := by
  have rp : (0:ℝ) < r := by linarith
  have hn : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith)
  let a : ℝ := 27/100/r
  let b : ℝ := 5/2/r
  have ap : 0 < a := by unfold a; positivity
  have ab : a < b := div_lt_div_of_pos_right (by norm_num) rp
  have by' : b ≤ y := (div_le_iff₀ rp).mpr (by linarith)
  have bu : b < 1 := by linarith
  have bu' : b*(1-b)^(r-1) < a*(1-a)^(r-1) := by
    have e : b/a = 250/27 := by unfold a b; field_simp; ring
    have h := endpoint_ratio hr
    rw [← e,div_pow,div_lt_div_iff₀ ap (pow_pos (sub_pos.mpr bu) _)] at h
    linarith
  have hby : y*(1-y)^(r-1) ≤ b*(1-b)^(r-1) := by
    rcases by'.eq_or_lt with h|h
    · rw [h]
    have e : b*r = 5/2 := div_mul_cancel₀ _ rp.ne'
    exact (freq_bern hn (ap.trans ab) bu (show y < 1 by linarith) (by
      rw [mul_comm (y-b)]
      exact mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr h))).le
  by_contra! le
  change a ≤ x at le
  have xp := ap.trans_le le
  by_cases h : 1 ≤ x*r
  · exact hs.not_gt (freq_bern hn xp (by linarith) (by linarith) (by
      rw [mul_comm (y-x)]
      exact mul_lt_mul_of_pos_right (by linarith) (sub_pos.mpr hx)))
  have ax : a*(1-a)^(r-1) ≤ x*(1-x)^(r-1) := by
    rcases le.eq_or_lt with e|e
    · rw [e]
    exact (freq_bern hn xp (by linarith) (by linarith) (by
      rw [mul_comm (a-x)]
      exact mul_lt_mul_of_neg_right (by linarith) (sub_neg.mpr e))).le
  exact bu'.not_ge (ax.trans (hs.trans hby))
end EF

namespace EF
theorem section_small {r : ℕ} {x p : ℝ} (hp : 1/2 < p) (hu : p < 1)
    (hc : 5/2 ≤ (r:ℝ)*(1-p)) (hl : (1+odds p)*x < odds p)
    (h : (1+odds p)^r*x*(1-x)^(r-1) ≤ odds p) :
    x < 27/100/(r:ℝ) := by
  have h0 : 0 < p := by linarith
  have e : p*(1+odds p) = 1 := by unfold odds; field_simp; ring
  have f : p*odds p = 1-p := by unfold odds; field_simp
  have hr : 6 ≤ r := by
    by_contra! hn
    have h5 : (r:ℝ) ≤ 5 := by exact_mod_cast (show r ≤ 5 by omega)
    linarith [mul_le_mul_of_nonneg_right h5 (sub_pos.mpr hu).le]
  apply frequency_small (by exact_mod_cast hr) (by linarith) hc
  · have a := mul_lt_mul_of_pos_left hl h0
    rwa [← mul_assoc,e,one_mul,f] at a
  · have a := mul_le_mul_of_nonneg_left h (pow_pos h0 r).le
    rw [← mul_assoc,← mul_assoc,← mul_pow,e,one_pow,one_mul,
      show p^r = p^(r-1)*p by rw [← pow_succ,Nat.sub_add_cancel (by omega)],mul_assoc,f,
      mul_comm _ (1-p)] at a
    simpa using a
end EF
