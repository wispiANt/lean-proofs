module
public import Krivine.CertScale

@[expose] public section

namespace Krivine.Cert
open PowerSeries Expr
noncomputable section

theorem denom_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (denom n : ℝ) := by
  have hp : 0 < n := by omega
  have hq : 0 < n-1 := by omega
  unfold denom
  split <;> positivity

theorem unscale {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c)
    (hx : 0 < x) (hy : 0 < y) (hX : x ≤ 1) (hY : y ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (hb : Bound n) :
    |coeff (2*n+1) c| ≤ 1 / ((2*n+1).factorial : ℝ) + (1-x*y) / (denom n : ℝ) := by
  have hd := denom_pos hn
  let t := x*y
  have ht : 0 < t := mul_pos hx hy
  let a := 1/x-1
  let b := 1/y-1
  have ha : 0 ≤ a := sub_nonneg.mpr ((le_div_iff₀ hx).mpr (by simpa using hX))
  have hb' : 0 ≤ b := sub_nonneg.mpr ((le_div_iff₀ hy).mpr (by simpa using hY))
  let d := (1+a)*(1+b)
  have htd : t*d = 1 := by
    simp only [d, a, b, t, add_sub_cancel]
    field_simp
  have h0 : t^n * d^n = 1 := by rw [← mul_pow, htd, one_pow]
  have h1 : t^n * d^(n-1) = t := by
    calc
      _ = t * (t^(n-1)*d^(n-1)) := by
        conv => lhs; rw [show n = n-1+1 by omega, pow_succ']
        simp [mul_assoc]
      _ = t := by rw [← mul_pow, htd, one_pow, mul_one]
  have h2 : t^n * |val a b (A n 0)| = ((2*n+1).factorial : ℝ) * |coeff (2*n+1) c| := by
    have h := scaled_A hc hx hy n 0
    rw [actual_first] at h
    rw [← abs_of_pos (pow_pos ht n), ← abs_mul]
    unfold t a b
    rw [← h, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2*n+1).factorial)]
  have h3 := mul_le_mul_of_nonneg_left (hb a b ha hb') (pow_pos ht n).le
  change t^n * (_ * _) ≤ t^n * ((denom n : ℝ)*d^n +
    ((2*n+1).factorial : ℝ) * (d^n-d^(n-1))) at h3
  rw [mul_left_comm, h2, mul_add, mul_left_comm (t^n), h0,
    mul_left_comm (t^n), mul_sub, h0, h1, mul_one] at h3
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < (denom n : ℝ) * (2*n+1).factorial by positivity)]
  rw [mul_assoc]
  refine h3.trans_eq ?_
  unfold t
  field_simp [Nat.factorial_ne_zero]

theorem coeff_bound {x y : ℝ} {c : PowerSeries ℝ} (hc : Inverts x y c)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) (hb : Bound n) :
    |coeff (2*n+1) c| ≤ 1 / ((2*n+1).factorial : ℝ) + (1-x*y) / (denom n : ℝ) := by
  by_cases h : x*y = 0
  · rw [zero_case hc h, coeff_X, ite_eq_right (by omega), h, sub_zero, abs_zero]
    have := denom_pos hn
    positivity
  have hx' := lt_of_le_of_ne hx.1 (fun e => h (by rw [← e, zero_mul]))
  have hy' := lt_of_le_of_ne hy.1 (fun e => h (by rw [← e, mul_zero]))
  exact unscale hc hx' hy' hx.2 hy.2 hn hb

end
end Krivine.Cert
