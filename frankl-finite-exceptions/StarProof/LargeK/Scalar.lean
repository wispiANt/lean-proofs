module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The scalar inequality, for all `t ≥ 1`, `r ≥ 100t`, `k ≥ 2t`, `r d ≥ 3.5 (k+d)`, by one choice of parameters:
`s = t`, `h = r - t`, `x = 1/(h w)` with `w = d/(k-t+1)`. The extra rows let us use uniform exponential bounds, independent of t. -/
namespace StarProofLargeK
open Real

/-- `v e^{-v}` decreases for `v ≥ 1`. -/
theorem mul_exp_neg_le {a v : ℝ} (ha : 1 ≤ a) (hv : a ≤ v) : v * exp (-v) ≤ a * exp (-a) := by
  have h1 : v ≤ a * exp (v - a) := by
    have := add_one_le_exp (v - a)
    nlinarith
  calc v * exp (-v) ≤ a * exp (v - a) * exp (-v) := by gcongr
    _ = a * exp (-a) := by rw [mul_assoc, ← exp_add]; ring_nf

/-- upper bounds for `exp` of negative rationals -/
theorem exp_neg_le {a c : ℝ} (m j : ℕ) (hm : m ≠ 0) (hc : 0 < c) (h : a * m = j)
    (h2 : 1 ≤ (c)^m * (2.718:ℝ)^j) : exp (-a) ≤ c := by
  have he : (2.718:ℝ)^j ≤ exp (a * m) := by
    rw [h, ← mul_one (j:ℝ), exp_nat_mul]
    gcongr
    exact (by norm_num : (2.718:ℝ) ≤ 2.7182818283).trans exp_one_gt_d9.le
  have h3 : exp (-a) ^ m ≤ c ^ m := by
    rw [← exp_nat_mul, show (m:ℝ) * -a = -(a*m) by ring, exp_neg]
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact h2.trans (by gcongr)
  exact le_of_pow_le_pow_left₀ hm hc.le h3

/-- **The scalar inequality.** Here `n = k + d`, `h = r - t`, `s = t`. -/
theorem scalar {t r k d : ℕ} (ht : 1 ≤ t) (hr : 100*t ≤ r) (hk : 2*t ≤ k)
    (hq : 7*(k+d) ≤ 2*(r*d)) : ∃ x w g : ℝ, 0 < x ∧ x < 1 ∧ w = d/((k:ℝ)-t+1) ∧
      g = 1 - (1-x)*(d/((k:ℝ)+d)) ∧ 0 < g ∧ g^(r-t)/x < 1 ∧
      (1+x*w)^(t*(r-t)) * g^((r-t)*t) * (1+w)^(t*t) < 1 - g^(r-t)/x := by
  obtain ⟨h, rfl⟩ : ∃ h, r = t + h := ⟨r-t, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · omega
    · exact h0
  have hT : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hH : 99*(t:ℝ) ≤ h := by exact_mod_cast (by omega : 99*t ≤ h)
  have hK : 2*(t:ℝ) ≤ k := by exact_mod_cast hk
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hQ : 7*((k:ℝ)+d) ≤ 2*(((t:ℝ)+h)*d) := by exact_mod_cast hq
  have hH0 : 0 < (h:ℝ) := by linarith
  have hK0 : 0 < (k:ℝ) := by linarith
  have hM : 0 < (k:ℝ)-t+1 := by linarith
  have hN : 0 < (k:ℝ)+d := by linarith
  set w : ℝ := d/((k:ℝ)-t+1) with hw
  set q : ℝ := d/((k:ℝ)+d) with hqdef
  set p : ℝ := k/((k:ℝ)+d) with hpdef
  have hw0 : 0 < w := by positivity
  have hq0 : 0 < q := by positivity
  have hp0 : 0 < p := by positivity
  have hpq : p = 1 - q := by rw [hpdef, hqdef]; field_simp; ring
  have hq1 : q < 1 := by linarith
  -- the hypothesis on `d`
  have hrq : 7/2 ≤ ((t:ℝ)+h)*q := by
    rw [hqdef, ← mul_div_assoc, le_div_iff₀ hN]; linarith
  have hqw : q ≤ w := by
    rw [hqdef, hw]; exact div_le_div_of_nonneg_left (by linarith) hM (by linarith)
  -- k ≥ 2t gives a uniform comparison even when w is large.
  have hwL : p*w ≤ q*2 := by
    rw [hpdef, hw, hqdef, div_mul_div_comm, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have ht2 : (k:ℝ) ≤ 2*(k-t+1) := by linarith
    calc (k:ℝ)*d*(k+d) ≤ 2*(k-t+1)*d*(k+d) := by gcongr
      _ = _ := by ring
  have hhq : 3.4 ≤ h*q := by
    linarith [mul_le_mul_of_nonneg_right hH hq0.le]
  have hhw : 3.4 ≤ h*w := hhq.trans (by gcongr)
  set x : ℝ := 1/(h*w) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by positivity)]; linarith
  have hxw : x*w = 1/h := by rw [hx]; field_simp
  have hqx : q*x ≤ p*(1/h) := by
    have : q = w * (((k:ℝ)-t+1)/(k+d)) := by rw [hqdef, hw]; field_simp
    rw [this, mul_right_comm, mul_comm w x, hxw, mul_comm]
    gcongr
    rw [hpdef]; gcongr; linarith
  set g : ℝ := 1 - (1-x)*q with hg
  have hgp : g ≤ p*(1+1/h) := by rw [hg, mul_add, mul_one]; linarith
  have hg0 : 0 < g := by rw [hg]; linarith [mul_pos hx0 hq0]
  -- `(1+c/h)^h ≤ e^c`
  have hc : (1+1/(h:ℝ))^h ≤ exp 1 := by
    calc _ ≤ (exp (1/(h:ℝ)))^h := by
          gcongr; rw [add_comm]; exact add_one_le_exp _
      _ = _ := by rw [← exp_nat_mul]; congr 1; field_simp
  have hpe : p ≤ exp (-q) := by
    have := add_one_le_exp (-q); linarith
  have hgh : g^h ≤ p^h * exp 1 := by
    calc g^h ≤ (p*(1+1/h))^h := by gcongr
      _ = p^h * (1+1/(h:ℝ))^h := mul_pow _ _ _
      _ ≤ _ := by gcongr
  -- For θ, keep one p to cancel w and use v exp(-v) decreasing
  -- for v = (h-1)q ≥ 3.4.
  have hth : g^h/x ≤ 0.64 := by
    obtain ⟨j, rfl⟩ : ∃ j, h = j+1 := ⟨h-1, by omega⟩
    push_cast at hH hrq hx
    have hJ : 98*(t:ℝ) ≤ j := by linarith
    have hJ0 : 0 < (j:ℝ) := by linarith
    have hv : 3.4 ≤ j*q := by
      linarith [mul_le_mul_of_nonneg_right hJ hq0.le,
        mul_le_mul_of_nonneg_right hT hq0.le]
    have hj : ((j:ℝ)+1)/j ≤ 1.02 := by rw [div_le_iff₀ hJ0]; linarith
    have hv' := mul_exp_neg_le (by norm_num) hv
    calc g^(j+1)/x ≤ p^(j+1) * exp 1 / x := by gcongr
      _ = exp 1 * (j+1) * p^j * (p*w) := by rw [hx, pow_succ]; field_simp
      _ ≤ exp 1 * (j+1) * (exp (-q))^j * (q*2) := by gcongr
      _ = 2 * exp 1 * ((j+1)/j) * (j*q*exp (-(j*q))) := by
        rw [← exp_nat_mul, mul_neg]; field_simp
      _ ≤ 2 * exp 1 * 1.02 * (3.4 * exp (-3.4)) := by gcongr
      _ = 6.936 * exp (-2.4) := by
        rw [show (-2.4:ℝ) = 1 + -3.4 by norm_num, exp_add]; ring
      _ ≤ _ := by
        have := exp_neg_le (a := 2.4) (c := 0.092) 5 12
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith
  -- In the first factor, pair t copies of p with (1+w) and use
  -- (h-2t)q ≥ 3.3 for the remaining exponential loss.
  have h1w : p*(1+w) ≤ exp q := by
    rw [mul_add, mul_one]; linarith [add_one_le_exp q]
  have hA : (1+x*w)^(t*h) * g^(h*t) * (1+w)^(t*t) ≤ 0.28 := by
    obtain ⟨m, hm⟩ : ∃ m, h = m + t := ⟨h-t, by omega⟩
    have hmR : (h:ℝ) = m + t := by exact_mod_cast hm
    have hbase : (1+x*w)^h * g^h * (1+w)^t ≤ exp (-1.3) := by
      calc (1+x*w)^h * g^h * (1+w)^t ≤ exp 1 * (p^h * exp 1) * (1+w)^t := by
            rw [hxw]; gcongr
        _ = exp 2 * (p^m * (p*(1+w))^t) := by
            rw [show (2:ℝ) = 1+1 by norm_num, exp_add, hm, pow_add, mul_pow]; ring
        _ ≤ exp 2 * ((exp (-q))^m * (exp q)^t) := by gcongr
        _ ≤ _ := by
            rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
            linarith [mul_le_mul_of_nonneg_right hH hq0.le, congrArg (· * q) hmR]
    calc _ = ((1+x*w)^h * g^h * (1+w)^t)^t := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm t h]
      _ ≤ (exp (-1.3))^t := by gcongr
      _ ≤ exp (-1.3) := by rw [← exp_nat_mul, exp_le_exp]; linarith
      _ ≤ _ := exp_neg_le 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨x, w, g, hx0, hx1, rfl, rfl, hg0, by linarith, by linarith⟩

end StarProofLargeK
