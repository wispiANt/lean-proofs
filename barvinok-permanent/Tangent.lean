module
public import Slope

@[expose] public section
noncomputable section
namespace Barvinok.Shape
open Real

def gap (s q r : ℝ) :=
  B s + s * deriv B s + ((1 - 2*s*deriv B s)*r + deriv B s*q*r^2 - 1 - log r) - B q

theorem log_remainder {r : ℝ} (hr : 0 < r) : (√r - 1)^2 ≤ r - 1 - log r := by
  have h := log_le_sub_one_of_pos (sqrt_pos_of_pos hr)
  rw [log_sqrt hr.le] at h
  linarith [sq_sqrt hr.le]

theorem quadratic {r : ℝ} (hr : 0 < r) (hu : r ≤ 2) :
    (r-1)^2/6 ≤ r - 1 - log r := by
  have h : √r ≤ 3/2 := by rw [sqrt_le_left (by norm_num)]; linarith
  have he : (√r + 1)^2 ≤ 6 := by nlinarith [sq_sqrt hr.le]
  have e := mul_le_mul_of_nonneg_left he (sq_nonneg (√r - 1))
  rw [← mul_pow, show (√r-1)*(√r+1) = r-1 by nlinarith [sq_sqrt hr.le]] at e
  linarith [log_remainder hr]

variable {s q r : ℝ}

theorem near_gap (hs : 0 < s) (hd : s ≤ 1/1000000000) (hq : 0 < q)
    (hr : 0 < r) (hu : r ≤ 2) (hm : q*(deriv B s)^2 ≤ 1/64) :
    0 ≤ gap s q r ∧ (gap s q r = 0 → q = s ∧ r = 1) := by
  have h := strong_tangent hs hd hq hm
  have hb : 0 < deriv B s := by linarith [slope_lower hs hd]
  have e : 2*(deriv B s * (q-s))^2 + deriv B s*q*(r-1)^2 ≤ gap s q r := by
    unfold gap
    linarith [quadratic hr hu, sq_nonneg (6*deriv B s*(q-s)+(r-1))]
  have h1 : 0 ≤ 2*(deriv B s * (q-s))^2 := by positivity
  have h2 : 0 ≤ deriv B s*q*(r-1)^2 := by positivity
  refine ⟨by linarith, fun hz => ?_⟩
  have e1 : (deriv B s * (q-s))^2 = 0 := by linarith
  have e2 : deriv B s*q*(r-1)^2 = 0 := by linarith
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp e1)).resolve_left hb.ne'),
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e2).resolve_left (mul_pos hb hq).ne'))⟩

theorem gap_mono (hs : 0 < s) (hd : s ≤ 1/1000000000) (hq : 0 < q)
    (hr : 2 < r) : gap s q 2 < gap s q r := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < r/2)
  rw [log_div (by positivity) (by positivity)] at h
  have hl := (small_lambda hs hd).2
  have hb : 0 < deriv B s := by linarith [slope_lower hs hd]
  unfold gap
  linarith [mul_pos (mul_pos hb hq) (show 0 < r^2-2^2 by nlinarith),
    mul_pos (show 0 < 1/2-2*s*deriv B s by linarith) (sub_pos.mpr hr)]

private theorem log_tangent (hr : 0 < r) (m : ℕ) :
    m * log 2 - ((2:ℝ)^m - 1)*r ≤ r - 1 - log r := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < (2:ℝ)^m*r)
  rw [log_mul (by positivity) hr.ne', log_pow] at h
  linarith

theorem low_ratio (hs : 0 < s) (hd : s ≤ 1/1000000000)
    (hq : 0 < q) (hu : q ≤ 1) (hr : 0 < r) (hl : r ≤ 0.295) : 0 < gap s q r := by
  have e := log_tangent hr 2
  have a := line_upper hq hu 0
  norm_num at e a
  have hb := slope_lower hs hd
  have h₁ : 0 < r-1-log r-1/2 := by linarith [log_two_gt_d9]
  have h₂ : 0 < r-1-log r-1+deriv B s*r^2 := by
    linarith [log_two_gt_d9, mul_le_mul_of_nonneg_right hb (sq_nonneg r), sq_nonneg (6*r-1)]
  have hc := mul_nonneg (small_lambda hs hd).1 (show 0 ≤ 1-2*r by linarith)
  unfold gap
  linarith [mul_nonneg (sub_nonneg.mpr hu) h₁.le, mul_pos hq h₂, hc, B_nonneg hs (by linarith)]
end Barvinok.Shape

namespace Barvinok.Shape
open Real
variable {s q r : ℝ}

private theorem ratio_zone (hs : 0 < s) (hd : s ≤ 1/1000000000)
    (hq : 0 < q) (hu : q ≤ 1) (hr' : r ≤ 2)
    (m : ℕ) (hm : (1/2 + m/2 * log 2) ≤ 9.8*r^2)
    (hl : 1/(2*2^m) + 3/1000000 < r-1-log r) : 0 < gap s q r := by
  have h := line_upper hq hu m
  have hb := slope_lower hs hd
  have e := mul_le_mul_of_nonneg_right
    (hm.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg r))) hq.le
  have hc := mul_nonneg (small_lambda hs hd).1 (show 0 ≤ 4-2*r by linarith)
  unfold gap
  linarith [B_nonneg hs (by linarith), (small_lambda hs hd).2]

private theorem mid_ratio (hs : 0 < s) (hd : s ≤ 1/1000000000)
    (hq : 0 < q) (hu : q ≤ 1) (hr : 0.295 ≤ r) (hr' : r ≤ 0.9) : 0 < gap s q r := by
  have hp : 0 < r := by linarith
  have ht := log_tangent hp 1
  norm_num at ht
  rcases le_total r 0.4 with h|h
  · apply ratio_zone hs hd hq hu (by linarith) 1
    · norm_num
      nlinarith [log_two_lt_d9]
    · norm_num
      linarith [log_two_gt_d9]
  rcases le_total r 0.6 with h'|h'
  · apply ratio_zone hs hd hq hu (by linarith) 3
    · norm_num
      nlinarith [log_two_lt_d9]
    · norm_num
      linarith [log_two_gt_d9]
  · apply ratio_zone hs hd hq hu (by linarith) 8
    · norm_num
      nlinarith [log_two_lt_d9]
    · have he : √r ≤ 0.95 := by rw [sqrt_le_left (by norm_num)]; linarith
      norm_num
      nlinarith [log_remainder hp]

theorem far_gap (hs : 0 < s) (hd : s ≤ 1/1000000000)
    (hq : 0 < q) (hu : q ≤ 1) (hr : 0 < r) (hr' : r ≤ 2)
    (hm : 1/64 ≤ q*(deriv B s)^2) : 0 < gap s q r := by
  rcases le_total r 0.295 with l|l
  · exact low_ratio hs hd hq hu hr l
  rcases le_total r 0.9 with m|m
  · exact mid_ratio hs hd hq hu l m
  have hb := slope_lower hs hd
  have hp : 0 < deriv B s := by linarith
  have he : 1000*s ≤ q := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    linarith [slope_small hs hd]
  have e := mul_le_mul_of_nonneg_right he hp.le
  have h := mul_le_mul_of_nonneg_left (show 0.81 ≤ r^2 by nlinarith) (mul_pos hp hq).le
  have hc := mul_nonneg (small_lambda hs hd).1 (show 0 ≤ 4-2*r by linarith)
  unfold gap
  linarith [B_nonneg hs (by linarith), large_q hq hu hb hm, log_le_sub_one_of_pos hr,
    mul_pos hp hq]

theorem gap_nonnegative (hs : 0 < s) (hd : s ≤ 1/1000000000)
    (hq : 0 < q) (hu : q ≤ 1) (hr : 0 < r) :
    0 ≤ gap s q r ∧ (gap s q r = 0 → q = s ∧ r = 1) := by
  have aux (z : ℝ) (hz : 0 < z) (hz' : z ≤ 2) :
      0 ≤ gap s q z ∧ (gap s q z = 0 → q = s ∧ z = 1) := by
    rcases le_total (q*(deriv B s)^2) (1/64) with h|h
    · exact near_gap hs hd hq hz hz' h
    · have hp := far_gap hs hd hq hu hz hz' h
      exact ⟨hp.le, fun e => (hp.ne' e).elim⟩
  rcases le_or_gt r 2 with h|h
  · exact aux r hr h
  · have hp := (aux 2 (by norm_num) le_rfl).1.trans_lt (gap_mono hs hd hq h)
    exact ⟨hp.le, fun e => (hp.ne' e).elim⟩

theorem comparison (hs : 0 < s) (hd : s ≤ 1/1000000000) : Comparison B s (deriv B s) := by
  intro q a hq hu ha _ hz
  rcases hq.eq_or_lt with rfl|hp
  · have h := slack_zero_marginal B (by linarith [slope_lower hs hd] : 0 < deriv B s)
      (by linarith [(small_lambda hs hd).2] : s*deriv B s < 1/2) ha
    exact ⟨h.1,fun e => ⟨(h.2.mp e).symm, Or.inl (h.2.mp e)⟩⟩
  have ap : 0 < a := lt_of_le_of_ne ha (fun e => hp.ne' (hz e.symm))
  have h := gap_nonnegative hs hd hp hu (div_pos ap hp)
  rw [slack_ratio B s (deriv B s) hp ap]
  refine ⟨mul_nonneg hp.le h.1, fun e => ?_⟩
  obtain ⟨e₁,e₂⟩ := h.2 ((mul_eq_zero.mp e).resolve_left hp.ne')
  have he := (div_eq_one_iff_eq hp.ne').mp e₂
  exact ⟨he.symm, Or.inr (he.trans e₁)⟩
end Barvinok.Shape
