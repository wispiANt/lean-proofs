module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Joined.RoundingAnchor

@[expose] public section

open Finset

namespace WindowRanks

/-- A real phase has sine squared at least four times the squared
distance of its period-normalized value to the integers. -/
theorem integer_distance_sin_sq (x : ℝ) :
    4 * integerDistanceSq x ≤ (Real.sin (Real.pi * x))^2 := by
  let z := round x
  let y := x - (z : ℝ)
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have hpy : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  have hh := Real.mul_abs_le_abs_sin hpy
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hh
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg y)) hh 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  have hperiod : Real.pi * x = Real.pi * y + (z : ℝ) * Real.pi := by unfold y; ring
  rw [hperiod, Real.sin_add_int_mul_pi, mul_pow]
  have hz : ((-1 : ℝ)^z)^2 = 1 := by
    rw [← sq_abs, abs_zpow, abs_neg, abs_one, one_zpow, one_pow]
  rw [hz, one_mul]
  norm_num [integerDistanceSq, y, z] at hsq ⊢
  exact hsq

/-- Squared modulus of one Bernoulli phase factor. -/
theorem bernoulli_phase_norm_sq (p x : ℝ) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)‖^2 =
      1 - 4 * p * (1 - p) * (Real.sin (Real.pi * x))^2 := by
  let t := 2 * Real.pi * x
  change ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖^2 = _
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    zero_mul, sub_zero, zero_add, add_zero]
  have hTrig := Real.sin_sq_add_cos_sq t
  have hcos : Real.cos t = 1 - 2 * (Real.sin (Real.pi * x))^2 := by
    unfold t
    rw [mul_assoc, Real.cos_two_mul_eq_one_sub]
  calc
    _ = (1 - p)^2 + 2 * (1 - p) * p * Real.cos t +
        p^2 * ((Real.sin t)^2 + (Real.cos t)^2) := by ring
    _ = _ := by rw [hTrig, hcos]; ring

/-- In the swap regime (p ≤ 1/2), the modulus of one phase factor
is bounded by the exponential of minus four times the weighted
squared distance to the integers. -/
theorem bernoulli_phase_norm_le (p x : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)‖ ≤
      Real.exp (-(4 * p * integerDistanceSq x)) := by
  have hp₀ := hp.1
  have hh := bernoulli_phase_norm_sq p x
  have hs : (1 / 2 : ℝ) ≤ 1 - p := by linarith only [hp.2]
  have hsin := integer_distance_sin_sq x
  have hgeom : 8 * p * integerDistanceSq x ≤ 4 * p * (1 - p) * (Real.sin (Real.pi * x))^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hsin (show 0 ≤ 2 * p by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hs
      (show 0 ≤ 4 * p * (Real.sin (Real.pi * x))^2 by positivity)
    nlinarith only [h₁, h₂]
  have hExp : 1 - 8 * p * integerDistanceSq x ≤ Real.exp (-(8 * p * integerDistanceSq x)) := by
    linarith only [Real.add_one_le_exp (-(8 * p * integerDistanceSq x))]
  have hsq : ‖((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)‖^2 ≤
      (Real.exp (-(4 * p * integerDistanceSq x)))^2 := by
    rw [hh, ← Real.exp_nat_mul]
    convert (sub_le_sub_left hgeom 1).trans hExp using 1
    push_cast
    ring
  nlinarith only [hsq, norm_nonneg (((1 - p : ℝ) : ℂ) +
    (p : ℂ) * Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)),
    Real.exp_pos (-(4 * p * integerDistanceSq x))]

/-- Conditional independence of the swaps multiplies their phase
factors, giving the finite exponential bound used in §24.4(5). -/
theorem matching_phase_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) (1 / 2)) (δ : ι → ℝ) :
    ‖∑ X : ι → Bool, ∏ i, if X i then
        (p : ℂ) * Complex.exp ((↑(2 * Real.pi * δ i) : ℂ) * Complex.I)
      else ((1 - p : ℝ) : ℂ)‖ ≤
      Real.exp (-(4 * p * (∑ i, integerDistanceSq (δ i)))) := by
  classical
  let F (i : ι) (e : Bool) :=
    if e then (p : ℂ) * Complex.exp ((↑(2 * Real.pi * δ i) : ℂ) * Complex.I)
    else ((1 - p : ℝ) : ℂ)
  change ‖∑ X : ι → Bool, ∏ i, F i (X i)‖ ≤ _
  rw [(Fintype.prod_sum F).symm]
  unfold F
  have hsum (i : ι) :
      (∑ e : Bool, if e then
        (p : ℂ) * Complex.exp ((↑(2 * Real.pi * δ i) : ℂ) * Complex.I)
      else ((1 - p : ℝ) : ℂ)) =
      ((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.exp ((↑(2 * Real.pi * δ i) : ℂ) * Complex.I) := by
    rw [Fintype.sum_bool]
    simp [add_comm]
  simp_rw [hsum, norm_prod]
  have h := Finset.prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg _) (fun i _ => bernoulli_phase_norm_le p (δ i) hp)
  refine h.trans_eq ?_
  rw [← Real.exp_sum, ← neg_mul, mul_sum]
  apply congrArg Real.exp
  apply sum_congr rfl
  intro i _
  ring

end WindowRanks
