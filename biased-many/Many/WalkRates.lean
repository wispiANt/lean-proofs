module

public import Many.Frequency
public import Many.Walk

@[expose] public section


open Real Finset
namespace EF.Tail
variable {p c : ℝ} {r d : ℕ}

theorem pow_drop {b : ℝ} (hb : 0 < b) (h : c ≤ (d:ℝ)*(1-b)) :
    b^d ≤ exp (-c) := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow,log_exp]
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hb) (Nat.cast_nonneg d)]

theorem root_step (hp : 1/2 < p) (hu : p < 1) (hc : 0 < c) (hl : c < 1)
    (h : 1 ≤ exp (c*(d*(1-p)))*(1-c)) :
    1+odds p*(1-c*(1-p))^d ≤ (1+odds p)*(1-c*(1-p)) := by
  have b : 0 < 1-c*(1-p) := by nlinarith
  have hi := pow_drop (d := d) (c := c*(d*(1-p))) b (by linarith)
  rw [exp_neg] at hi
  rw [mul_comm] at h
  have he := hi.trans ((inv_le_iff_one_le_mul₀ (by positivity)).mpr h)
  have h0 : 0 < p := by linarith
  unfold odds
  field_simp
  rw [mul_comm c (1-p)] at he
  linarith only [mul_le_mul_of_nonneg_left he (sub_pos.mpr hu).le]

theorem half_rate (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p)) :
    let b := 1-85/100*(1-p)
    (1+odds p*b^(r/2) ≤ (1+odds p)*b) ∧ b^(r-r/2) ≤ 12/100 := by
  have h1 : (r:ℝ) ≤ 2*(↑(r/2:ℕ):ℝ)+1 := by exact_mod_cast (show r ≤ 2*(r/2)+1 by omega)
  have h2 : (r:ℝ) ≤ 2*(↑(r-r/2):ℝ) := by exact_mod_cast (show r ≤ 2*(r-r/2) by omega)
  constructor
  · apply root_step hp hu (by norm_num) (by norm_num)
    have h : 85/100*(9/4) ≤ 85/100*(↑(r/2:ℕ)*(1-p)) := by
      linarith [mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hu).le]
    have b := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 85/100*(9/4)) 9).trans (exp_le_exp.mpr h)
    norm_num [sum_range_succ,Nat.factorial] at b
    linarith
  · apply le_trans (pow_drop (c := 17/8) (by linarith) (by
      linarith [mul_le_mul_of_nonneg_right h2 (sub_pos.mpr hu).le]))
    rw [exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    have b := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 17/8) 10
    norm_num [sum_range_succ,Nat.factorial] at b
    linarith

theorem long_rate (hp : 1/2 < p) (hu : p < 1) (hc : 15/4 ≤ d*(1-p)) :
    1+odds p*(1-96/100*(1-p))^d ≤ (1+odds p)*(1-96/100*(1-p)) := by
  apply root_step hp hu (by norm_num) (by norm_num)
  have h : 3 ≤ 96/100*(d*(1-p)) := by linarith
  have b := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 18/5) 6).trans
    (exp_le_exp.mpr (show 18/5 ≤ 96/100*(d*(1-p)) by linarith))
  norm_num [sum_range_succ,Nat.factorial] at b
  linarith

theorem sharp_decay (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p)) :
    (r:ℝ)*odds p*p^r ≤ 34/1000 := by
  have h0 : 0 < p := by linarith
  have h1 : 1 ≤ r := by by_contra! he; rw [show r = 0 by omega] at hc; norm_num at hc
  have hl := Real.sum_range_le_log_div (x := (1-p)/(1+p))
    (by exact div_nonneg (by linarith) (by linarith))
    ((div_lt_iff₀ (by linarith)).mpr (by linarith)) 1
  have e : (1+(1-p)/(1+p))/(1-(1-p)/(1+p)) = 1/p := by field_simp; ring; exact mul_inv_cancel₀ h0.ne'
  rw [e,one_div p,log_inv] at hl
  simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at hl
  rw [div_le_iff₀ (by linarith)] at hl
  have dec : p^(r-1) ≤ exp (-(r*(1-p))) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_exp,
      Nat.cast_sub h1,Nat.cast_one]
    apply le_of_mul_le_mul_right _ (show 0 < 1+p by linarith)
    linarith only [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ (r:ℝ)-1 by exact sub_nonneg.mpr (by exact_mod_cast h1)),
      mul_le_mul_of_nonneg_left hc (sub_pos.mpr hu).le,hu]
  have scale : (r:ℝ)*odds p*p^r = r*(1-p)*p^(r-1) := by
    rw [show p^r = p^(r-1)*p by rw [← pow_succ,Nat.sub_add_cancel h1]]
    unfold odds
    field_simp
  rw [scale]
  apply le_trans (mul_le_mul_of_nonneg_left dec (by linarith : 0 ≤ r*(1-p)))
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have b : 148 ≤ exp 5 := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5) 14)
    norm_num [sum_range_succ,Nat.factorial]
  have t := mul_le_mul b (add_one_le_exp (r*(1-p)-5)) (by linarith) (exp_pos _).le
  rw [← exp_add,show 5+(r*(1-p)-5) = (r:ℝ)*(1-p) by ring] at t
  linarith

theorem full_rate (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p)) :
    ∃ b : ℝ, 0 < b ∧ 1+odds p*b^r ≤ (1+odds p)*b ∧
      b^r*(1+odds p)^r ≤ 9/8 := by
  have h0 : 0 < p := by linarith
  have rp : 0 < (r:ℝ) := by nlinarith
  have hw : 0 < odds p := div_pos (by linarith) h0
  let x : ℝ := 1/10/r
  have xp : 0 < x := by unfold x; positivity
  have e : (r:ℝ)*x = 1/10 := by unfold x; field_simp
  have sm : (1+x)^r ≤ 9/8 := by
    have b := one_add_mul_le_pow (show -2 ≤ -x/(1+x) by
      rw [le_div_iff₀ (by positivity)]; linarith) r
    rw [show 1+ -x/(1+x) = (1+x)⁻¹ by field_simp; ring,inv_pow] at b
    have h : 9/10 ≤ ((1+x)^r)⁻¹ := by
      apply le_trans _ b
      rw [← mul_div_assoc,mul_neg,e]
      field_simp
      linarith
    rw [← one_div ((1+x)^r),le_div_iff₀ (by positivity)] at h
    linarith
  have v : (1+odds p)*p = 1 := by unfold odds; field_simp; ring
  refine ⟨p*(1+x),by positivity,?_,?_⟩
  · rw [← mul_assoc (1+odds p),v,one_mul,mul_pow]
    have b := mul_le_mul (sharp_decay hp hu hc) sm (by positivity) (by norm_num)
    apply le_of_mul_le_mul_left _ rp
    linarith only [b,e]
  · rw [← mul_pow,show p*(1+x)*(1+odds p) = 1+x by
      rw [mul_comm _ (1+odds p),← mul_assoc,v,one_mul]]
    exact sm
end EF.Tail
