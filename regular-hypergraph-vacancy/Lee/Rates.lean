module

public import Lee.Iteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Lee
open Real Filter
open scoped Topology

variable {q k d : ℕ} {z x A D b : ℝ}

noncomputable def lowerRate (k d : ℕ) :=
  (d : ℝ)^(-3/(2*(k : ℝ))) * log d ^ 2

lemma rate_compare (hk : 3 ≤ k) :
    ∀ᶠ d : ℕ in atTop, upperRate k d ≤ error k d ∧ lowerRate k d ≤ error k d := by
  have hl : ∀ᶠ d : ℕ in atTop, 1 ≤ log d :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  by_cases h : k = 3
  · subst k
    filter_upwards [hl] with d hd
    unfold upperRate lowerRate error
    norm_num
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd)
  have hk' : (3 : ℝ) < k := by exact_mod_cast (show 3 < k by omega)
  have he : 0 < -1/((k : ℝ)-1) - -3/(2*k) := by
    have : 0 < (k : ℝ)-1 := by linarith
    field_simp
    linarith
  have ht := (isLittleO_log_rpow_rpow_atTop 2 he).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with d hd hd'
  have hp : (0 : ℝ) < d := by positivity
  simp only [Function.comp_apply,Real.rpow_two] at hd
  have ha := (div_lt_one (by positivity)).mp hd
  simp only [upperRate,lowerRate,error,h,ite_false,le_refl,true_and]
  rw [Real.rpow_sub hp] at ha
  exact (lt_div_iff₀ (by positivity)).mp ha |>.le.trans' (by rw [mul_comm])

lemma initial_scale (hk : 0 < k) (hz : 0 < z) (hd : 0 < d)
    (hx : x = (z*d)^(-1/(k : ℝ))) :
    0 < x ∧ log x = -1/(k : ℝ)*(log z + log d) ∧ (d : ℝ)*x^(k-1) = (z*x)⁻¹ := by
  have hk' : (0 : ℝ) < k := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  have hp : 0 < x := by rw [hx]; positivity
  refine ⟨hp,by rw [hx,log_rpow (by positivity),log_mul hz.ne' hd'.ne'],?_⟩
  have he : x^k = (z*d)⁻¹ := by
    rw [hx,← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ hk'.ne',Real.rpow_neg_one]
  apply mul_right_cancel₀ hp.ne'
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hk,he]
  field_simp

lemma potential_approx (hz : 0 < z) (hd : 0 < d) (hx : x = (z*d)^(-1/((q : ℝ)+1)))
    (hx' : x < 1) :
    pressure (q+1) d z - x^2 ≤ potential q d z x := by
  have hd' : (0 : ℝ) < d := by positivity
  have hp : 0 < x := by rw [hx]; positivity
  have hl : log x = -1/((q : ℝ)+1)*(log z + log d) := by
    rw [hx,log_rpow (by positivity),log_mul hz.ne' hd'.ne']
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (sub_pos.mpr hx'))
    (sub_pos.mpr hx').le
  unfold pressure potential entropy
  rw [Nat.cast_add,Nat.cast_one,log_mul hz.ne' hd'.ne',← hx,hl]
  field_simp
  linarith only [hu,show 0 ≤ (q : ℝ)*x^2 by positivity]

lemma rounds_bound (hk : 1 ≤ k) (hz : 0 < z) (hz' : z ≤ A) (hl : 1 ≤ log D)
    (he : log x = -1/(k : ℝ)*(log z + log D)) :
    rounds x ≤ (1+(A+1)/log 2)*log D := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha := hz.trans_le hz'
  have h : (log z + log D)/(k : ℝ) ≤ (A+1)*log D := by
    rw [div_le_iff₀ (by linarith)]
    have hu := le_mul_of_one_le_right (show 0 ≤ (A+1)*log D by
      have : 0 < log D := by linarith
      positivity) hk'
    nlinarith [log_le_self hz.le]
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  have ht := div_le_div_of_nonneg_right h hp.le
  unfold rounds
  rw [he]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith

lemma fee_bound (q : ℕ) (ha : 0 < A) (hl : 1 ≤ log D) :
    fee q A D ≤ fee q A (exp 1)*log D := by
  let c := ((q : ℝ)+2)*(√(cutoff q)+1)*q*2^q
  have h := le_mul_of_one_le_right
    (show 0 ≤ 2*density q*√(cutoff q)+A+10+c*(A+1) by unfold c density; positivity) hl
  unfold fee
  rw [log_exp]
  unfold c at h
  linarith

lemma scale_ratio (k d : ℕ) (hd : 0 < d) :
    scale k d * √(scale k d) = (d : ℝ)^(-3/(2*(k : ℝ))) := by
  have hp : (0 : ℝ) < d := by positivity
  unfold scale
  rw [sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp]
  congr 1
  ring

noncomputable def lowerConst (q : ℕ) (A b : ℝ) :=
  (1+(A+1)/log 2)*fee q A (exp 1)*b*√(A*b)

lemma budget_bound (hd : 0 < d) (hz : 0 < z) (hz' : z ≤ A) (hb : 0 < b)
    (hl : 1 ≤ log d) (hx : x = (z*d)^(-1/((q+1 : ℕ) : ℝ)))
    (hx' : x < 1) (hxb : x ≤ b*scale (q+1) d) :
    budget q A d x ≤ lowerConst q A b * lowerRate (q+1) d := by
  obtain ⟨hp,he,hw⟩ := initial_scale (by omega : 0 < q+1) hz hd hx
  rw [Nat.add_sub_cancel] at hw
  have ha := hz.trans_le hz'
  have hs := scale_pos (q+1) hd
  have hf := fee_pos q ha (show 1 ≤ (d : ℝ) by exact_mod_cast hd)
  have hu := rounds_bound (by omega : 1 ≤ q+1) hz hz' hl he
  have ht := mul_le_mul (fee_bound q ha hl) hxb hp.le
    (hf.le.trans (fee_bound q ha hl))
  have hr := zero_le_one.trans (rounds_ge hp hx'.le)
  have hg := sqrt_le_sqrt (mul_le_mul hz' hxb hp.le ha.le)
  unfold budget lowerConst lowerRate
  rw [hw,sqrt_inv,div_inv_eq_mul,← scale_ratio _ d hd]
  refine (mul_le_mul hu (mul_le_mul ht hg (sqrt_nonneg _)
    ((mul_pos hf hp).le.trans ht)) (by positivity) (hr.trans hu)).trans_eq ?_
  rw [← mul_assoc A b, sqrt_mul (mul_pos ha hb).le]
  ring

end Lee
