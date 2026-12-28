module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Last

/-- Passing from the uniform designation law to the tilted law costs
at most half of the exponential rate once h√m is sufficiently small. -/
theorem composition_tilt_tail_budget {A a C P S h : ℝ}
    (A0 : 0 ≤ A) (C0 : 0 ≤ C) (S0 : 0 ≤ S) (h0 : 0 ≤ h) (P0 : 0 < P)
    (SP : S ≤ P) (small : A * (h * P) ≤ a / 2) :
    √(Real.exp (A * (h * S ^ 2)) * (C * Real.exp (-a * P))) ≤
      √C * Real.exp (-(a / 4) * P) := by
  have s := pow_le_pow_left₀ S0 SP 2
  have a : A * (h * S ^ 2) ≤ a / 2 * P := by
    have m := mul_le_mul_of_nonneg_left s (mul_nonneg A0 h0)
    nlinarith only [m, mul_le_mul_of_nonneg_right small P0.le]
  rw [mul_left_comm, ← Real.exp_add, Real.sqrt_mul C0, Real.sqrt_eq_rpow (x := Real.exp _),
    ← Real.exp_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  linarith only [a]

/-- An exponential designation bound pays the number and width of the
long-clip layers. -/
theorem composition_tail_width_budget {B C a P z : ℝ}
    (B0 : 0 ≤ B) (BP : B ≤ P ^ 2) (P1 : 1 ≤ P) (C0 : 0 ≤ C) (a0 : 0 < a)
    (small : (12 * C / a ^ 3) * (1 / P) ≤ z) :
    (P + B) * (C * Real.exp (-a * P)) ≤ z := by
  have P0 : 0 < P := by linarith
  have expB := Real.pow_div_factorial_le_exp (a * P) (by positivity) 3
  norm_num at expB
  have expInv : Real.exp (-a * P) ≤ 6 / (a * P) ^ 3 := by
    rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos _)]
    have t := (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mp expB
    simpa only [mul_comm] using t
  have w : P + B ≤ 2 * P ^ 2 := by nlinarith only [BP, mul_nonneg (sub_nonneg.mpr P1) P0.le]
  calc
    _ ≤ (2 * P ^ 2) * (C * (6 / (a * P) ^ 3)) :=
      mul_le_mul w (mul_le_mul_of_nonneg_left expInv C0) (by positivity) (by positivity)
    _ = (12 * C / a ^ 3) * (1 / P) := by field_simp [a0.ne', P0.ne']; ring
    _ ≤ _ := small

/-- Composition's drift and transition error is small when both
normalized scales are small. -/
theorem composition_scale_budget {h S P z : ℝ} (h0 : 0 ≤ h) (S0 : 0 ≤ S) (P0 : 0 < P)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (hs : h * S ≤ z) (sp : S / P ≤ z) :
    S / P + (S / P) ^ 2 + (S / P) ^ 3 + h * S * (1 + S / P) ≤ 5 * z := by
  have r0 : 0 ≤ S / P := div_nonneg S0 P0.le
  have r1 := sp.trans z1
  have q : (S / P) ^ 2 ≤ S / P := by nlinarith only [mul_le_of_le_one_left r0 r1]
  have c : (S / P) ^ 3 ≤ S / P := by
    have a := mul_le_of_le_one_left (sq_nonneg (S / P)) r1
    nlinarith only [a, q]
  have d := mul_le_mul hs (show 1 + S / P ≤ 2 by linarith only [r1]) (show 0 ≤ 1 + S / P by linarith) z0
  linarith only [sp, q, c, d]

end Last

namespace Last

/-- Raise the square-root-width designation tail through any fixed
integer power, with one inverse width left for the error budget. -/
theorem composition_exponential_power {a C P : ℝ}
    (a0 : 0 < a) (C0 : 0 ≤ C) (P0 : 0 < P) (k : ℕ) :
    P ^ k * (C * Real.exp (-a * P)) ≤
      (C * ((k + 1).factorial : ℝ) / a ^ (k + 1)) * (1 / P) := by
  have f0 : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have b := Real.pow_div_factorial_le_exp (a * P) (by positivity) (k + 1)
  have e : Real.exp (-a * P) ≤ ((k + 1).factorial : ℝ) / (a * P) ^ (k + 1) := by
    rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_eq_div,
      div_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀ f0).mp b |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ P ^ k * (C * (((k + 1).factorial : ℝ) / (a * P) ^ (k + 1))) := by gcongr
    _ = _ := by rw [mul_pow, pow_succ P]; field_simp [a0.ne', P0.ne']

end Last
