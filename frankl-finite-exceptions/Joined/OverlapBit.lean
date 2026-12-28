module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

private theorem fourth_small_coordinate (a b t : ℝ) (ht : |t| ≤ 1 / 4) :
    (a + b*t)^4 ≤ a^4 + 4*a^3*b*t + (1/2)*a^2*b^2 + (3/256)*b^4 := by
  have ht2 : t^2 ≤ (1/4 : ℝ)^2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have ht4 : t^4 ≤ (1/4 : ℝ)^4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg t) ht2 2
  have hcross : 4*a*(b*t)^3 ≤ 2*a^2*(b*t)^2 + 2*(b*t)^4 := by
    nlinarith only [mul_nonneg (sq_nonneg (a-b*t)) (sq_nonneg (b*t))]
  nlinarith only [hcross, mul_le_mul_of_nonneg_left ht2
    (show 0 ≤ 8*a^2*b^2 by positivity), mul_le_mul_of_nonneg_left ht4
    (show 0 ≤ 3*b^4 by positivity)]

/-- The one-coordinate fourth-moment bound for a small multiplier. A centered
standardized bit fits the hypotheses when the bit probabilities stay away
from zero and one. -/
theorem centered_noise_fourth {Ω : Type*} [Fintype Ω] (μ z : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hz : ∑ x, μ x * z x = 0)
    (η a b : ℝ) (hη : ∀ x, |η * z x| ≤ 1/4) :
    (∑ x, μ x * (a + η*b*z x)^4) ≤ (a^2 + b^2)^2 := by
  calc
    _ ≤ ∑ x, μ x * (a^4 + (4*a^3*b*η)*(z x) + (1/2)*a^2*b^2 + (3/256)*b^4) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ x)
      have h := fourth_small_coordinate a b (η * z x) (hη x)
      convert h using 1 <;> ring
    _ = a^4 + (1/2)*a^2*b^2 + (3/256)*b^4 := by
      have he (x : Ω) : μ x * (a^4 + (4*a^3*b*η)*(z x) + (1/2)*a^2*b^2 + (3/256)*b^4) =
          μ x * a^4 + (4*a^3*b*η)*(μ x * z x) + μ x * ((1/2)*a^2*b^2) +
            μ x * ((3/256)*b^4) := by ring
      simp only [he, sum_add_distrib, ← sum_mul, ← mul_sum, hμ1, hz, one_mul,
        mul_zero, add_zero]
    _ ≤ _ := by nlinarith only [sq_nonneg (a*b), sq_nonneg (b^2)]

/-- A Bernoulli mass function. -/
def bernoulliWeight (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

/-- For a single bit, refresh with an independent draw except for the
specified probability of keeping the current bit. -/
def bitRefresh (p η : ℝ) (x y : Bool) : ℝ :=
  (1 - η) * bernoulliWeight p y + if x = y then η else 0

/-- The refresh operator contracts from (L^2) to (L^4) with keep
probability (1/20) for bits whose two atom masses are at least (1/16). -/
theorem bit_refresh_fourth (p : ℝ) (hp0 : 1/16 ≤ p) (hp1 : p ≤ 15/16)
    (f : Bool → ℝ) :
    (∑ x : Bool, bernoulliWeight p x * (∑ y : Bool, bitRefresh p (1/20) x y * f y)^4) ≤
      (∑ x : Bool, bernoulliWeight p x * (f x)^2)^2 := by
  let s := Real.sqrt (p * (1-p))
  have hs2 : s^2 = p * (1-p) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hlower : (1/25 : ℝ) ≤ p * (1-p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp0) (sub_nonneg.mpr hp1)]
  have hs : (1/5 : ℝ) ≤ s := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hs0
    rw [hs2]
    norm_num
    exact hlower
  have hs' : s ≠ 0 := by linarith
  let z (x : Bool) := ((if x then 1 else 0) - p) / s
  let m := p * f true + (1-p)*f false
  let d := s * (f true - f false)
  have hb : (univ : Finset Bool) = {true, false} := by decide
  have hsum : (∑ x : Bool, bernoulliWeight p x) = 1 := by
    simp [hb, bernoulliWeight]
  have hz : (∑ x : Bool, bernoulliWeight p x * z x) = 0 := by
    simp [hb, bernoulliWeight, z]
    field_simp
    <;> ring
  have hη (x : Bool) : |(1/20 : ℝ) * z x| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/20)]
    unfold z
    rw [abs_div, abs_of_pos (by linarith : 0 < s), ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < s)]
    cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true, zero_sub, abs_neg,
      abs_of_nonneg (show 0 ≤ p by linarith), abs_of_nonneg (show 0 ≤ 1-p by linarith)] <;>
      linarith
  have hrefresh (x : Bool) : (∑ y : Bool, bitRefresh p (1/20) x y * f y) =
      m + (1/20)*d*z x := by
    cases x <;> simp [hb, bitRefresh, bernoulliWeight, m, d, z] <;> field_simp <;> ring
  have henergy : (∑ x : Bool, bernoulliWeight p x * (f x)^2) = m^2 + d^2 := by
    simp [hb, bernoulliWeight, d, mul_pow, hs2, m]
    ring
  simp only [hrefresh, henergy]
  exact centered_noise_fourth _ z (by intro x; cases x <;> simp [bernoulliWeight] <;> linarith)
    hsum hz (1/20) m d hη

end WindowSlices
