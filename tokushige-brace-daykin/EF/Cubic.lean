module

public import EF.WeightedCharge

@[expose] public section
namespace ThreeWise.Weighted
variable {k n : ℕ} {E : Family n} {q d B C : ℝ}

theorem cubic (hw : 1 ≤ q) (hn : k < n) (hk : 2 ≤ k)
    (hr : Reflection E k) (ctl : Control E k 2 B d)
    (hd : 0 ≤ d) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (lt : q*odds n k < 1)
    (step : q^3*odds n k ≤ 1)
    (first : correction k*B ≤ C^3)
    (next : (q+odds n k)^3*odds n k*(correction k*B) ≤ C^3) :
    (1-q*odds n k)*gain q E k ≤ (C*(q*odds n k))*d*(bin n k*q^k) := by
  have hq : 0 < q := by linarith
  have hp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have cc : 0 < correction k := div_pos (sub_pos.mpr hp) (by linarith)
  have xp := odds_pos hn (by omega)
  apply gain_le hw hn hk hr ctl hd hb (by positivity) lt
  · rw [le_div_iff₀ hq]
    linarith only [mul_le_mul_of_nonneg_right step xp.le]
  · rw [mul_pow C]
    apply le_trans _ (mul_le_mul_of_nonneg_right first (pow_nonneg (mul_pos hq xp).le _))
    exact le_of_eq (by field_simp;ring)
  rw [mul_pow C]
  apply le_trans _ (mul_le_mul_of_nonneg_right next (pow_nonneg (mul_pos hq xp).le _))
  rw [show 1+odds n k/q = (q+odds n k)/q by field_simp]
  exact le_of_eq (by norm_num;field_simp)

theorem quartic (hw : 1 ≤ q) (hn : k < n) (hk : 2 ≤ k)
    (hr : Reflection E k) (ctl : Control E k 3 4 d)
    (hd : 0 ≤ d) (lt : q*odds n k ≤ 0.27) (step : q^2*odds n k ≤ 1)
    (hx : odds n k ≤ 0.18) (hy : odds n k/q ≤ 0.12) :
    (1-q*odds n k)*gain q E k ≤ 0.29*d*(bin n k*q^k) := by
  have hq : 0 < q := by linarith
  have hp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have cc : 0 < correction k := div_pos (sub_pos.mpr hp) (by linarith)
  have xp := odds_pos hn (by omega)
  let x := odds n k
  let c := correction k
  have hc : c ≤ 1 := (div_le_one (by linarith : 0 < (k:ℝ))).mpr (by linarith)
  have b : c^2*4*x*(q*x)^4 ≤ 4*0.18*0.27^4 := by
    have h := mul_le_mul (pow_le_pow_left₀ cc.le hc 2) hx xp.le (by norm_num)
    have h' := mul_le_mul h (pow_le_pow_left₀ (mul_pos hq xp).le lt 4)
      (by positivity) (by norm_num)
    unfold x c at *
    linarith only [h']
  have st : (q*x)^3 ≤ x/q := by
    rw [le_div_iff₀ hq]
    have hh := pow_le_pow_left₀ (by positivity) step 2
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hh xp.le]
  apply gain_le hw hn hk hr ctl hd (by norm_num) (by norm_num) (by linarith) st
  · change (c*x^2*q)^3 * (4/c*q/x) ≤ _
    have ex : 0 < x := xp
    have ec : 0 < c := cc
    exact le_trans (le_of_eq (by field_simp : (c*x^2*q)^3 * (4/c*q/x) = c^2*4*x*(q*x)^4))
      (b.trans (by norm_num))
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ 1+odds n k/q)
    (add_le_add_right hy 1) 4) (show 0 ≤ (4:ℝ)*0.18*0.27^4 by norm_num)
  have h1 := mul_le_mul_of_nonneg_left b (show 0 ≤ (1+odds n k/q)^4 by positivity)
  apply le_trans _ ((h1.trans h).trans (by norm_num : (1+0.12:ℝ)^4*(4*0.18*0.27^4) ≤ 0.29^4))
  unfold c x
  have h2 := mul_le_mul_of_nonneg_left st (show 0 ≤
    (1+odds n k/q)^4*(correction k*(odds n k)^2*q)^3*(4/correction k*q/odds n k)/(odds n k/q)
      by positivity)
  unfold x at h2
  rw [div_mul_cancel₀ _ (div_pos xp hq).ne'] at h2
  apply le_trans _ (h2.trans_eq (by field_simp))
  exact le_of_eq (by norm_num;field_simp)
end ThreeWise.Weighted
