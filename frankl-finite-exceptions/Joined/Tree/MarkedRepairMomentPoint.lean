module

public import Joined.Tree.MarkedRepairBranch

@[expose] public section

open Finset

namespace WindowTree

/-- The same tilted failure estimate that controls the branch mean
also gives an exponential bound at each readable completed node.
The tilt penalty is absorbed before taking the moment power. -/
theorem marked_repair_failure_exponential (b : ℕ) (p p' δ κ T : ℝ)
    (hκ : 0 < κ) (hT : 0 ≤ T) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hp : 0 ≤ p)
    (hexp : p ≤ δ^(κ*b)) (hsmall : Real.exp T*δ^(κ/4) ≤ 1/4)
    (htilt : p' ≤ p+Real.sqrt p*Real.sqrt (Real.exp (2*T*b)-1)) :
    p' ≤ 2*(δ^(κ/4))^b := by
  have hu : p ≤ (δ^(κ/4))^b := by
    rw [← Real.rpow_mul_natCast hδ.le]
    exact hexp.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by
      nlinarith only [mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) b)]))
  have hsq : Real.sqrt p ≤ (δ^(κ/2))^b := by
    have hh := Real.sqrt_le_sqrt hexp
    rw [show Real.sqrt (δ^(κ*b)) = (δ^(κ/2))^b by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hδ.le,← Real.rpow_mul_natCast hδ.le]
      congr 1
      ring] at hh
    exact hh
  have hE : Real.sqrt (Real.exp (2*T*b)-1) ≤ (Real.exp T)^b := by
    refine (Real.sqrt_le_sqrt (sub_le_self _ zero_le_one)).trans_eq ?_
    rw [Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_nat_mul]
    congr 1
    ring
  have hprod : (δ^(κ/2))^b*(Real.exp T)^b ≤ (δ^(κ/4))^b := by
    rw [← mul_pow,show κ/2 = κ/4+κ/4 by ring,Real.rpow_add hδ]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_assoc,mul_comm (δ^(κ/4)) (Real.exp T)]
    exact mul_le_of_le_one_right (by positivity) (hsmall.trans (by norm_num))
  have hbnd := (mul_le_mul hsq hE (Real.sqrt_nonneg _) (by positivity)).trans hprod
  linarith only [htilt,hu,hbnd]

/-- A per-node exponential estimate pays the centered moment
cost with a constant proportional to the number of rows. -/
theorem marked_repair_moment_point (b : ℕ) (p δ κ h C : ℝ)
    (hδ : 0 < δ) (hh : 2 ≤ h) (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hsmall : (δ^(κ/4))^(2/h : ℝ) ≤ 1/2) (hbound : p ≤ 2*(δ^(κ/4))^b) :
    C*(b : ℝ)^2*p^(2/h : ℝ) ≤ 2*C*b := by
  let α : ℝ := 2/h
  let w := δ^(κ/4)
  have ha : 0 ≤ α := by positivity
  have ha₁ : α ≤ 1 := (div_le_one (by linarith)).mpr hh
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hlevel : p^α ≤ 2*(1/2 : ℝ)^b := by
    refine (Real.rpow_le_rpow hp hbound ha).trans ?_
    rw [Real.mul_rpow (by norm_num) (pow_nonneg hw _),← Real.rpow_natCast,
      ← Real.rpow_mul hw, mul_comm (b : ℝ) α,Real.rpow_mul_natCast hw]
    have h₂ : (2 : ℝ)^α ≤ 2 := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) ha₁)
    exact mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) hsmall _) (by positivity) (by norm_num)
  have hb : (b : ℝ) ≤ (2 : ℝ)^b := by
    exact_mod_cast (show b ≤ (2 : ℕ)^b from Nat.le_of_lt (Nat.lt_pow_self (a := 2) (n := b) (by decide)))
  have hb' : (b : ℝ)*(1/2 : ℝ)^b ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [← mul_pow]
    norm_num
  change C*(b : ℝ)^2*p^α ≤ _
  calc
    _ ≤ C*(b : ℝ)^2*(2*(1/2 : ℝ)^b) := mul_le_mul_of_nonneg_left hlevel (by positivity)
    _ = (2*C*b)*((b : ℝ)*(1/2 : ℝ)^b) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hb'

end WindowTree
