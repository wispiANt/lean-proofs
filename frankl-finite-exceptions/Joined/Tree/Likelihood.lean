module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- Normalization of the tilted law in §25.3(b), written using the
centred log weight. -/
noncomputable def normalizedLikelihood (P : Finset Ω) (μ L : Ω → ℝ) (x : Ω) : ℝ :=
  Real.exp (L x) / ∑ y ∈ P, μ y * Real.exp (L y)

private theorem exp_remainder_bound {x B : ℝ} (hB : 0 ≤ B) (hx : |x| ≤ B) :
    Real.exp x ≤ 1 + x + (1 + Real.exp B + B) * x^2 := by
  have hC : 1 ≤ 1 + Real.exp B + B := by linarith [Real.exp_pos B]
  by_cases hsmall : |x| ≤ 1
  · have hrem := le_trans (le_abs_self (Real.exp x - 1 - x))
      (Real.abs_exp_sub_one_sub_id_le hsmall)
    have hscaled := mul_le_mul_of_nonneg_right hC (sq_nonneg x)
    linarith
  · have hsq : 1 ≤ x^2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|x| - 1)]
    have hscaled := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1 + Real.exp B + B by linarith)
    have hle := (abs_le.mp hx).1
    have hexp := Real.exp_le_exp.mpr (abs_le.mp hx).2
    linarith

private theorem pair_square_identity (P : Finset Ω) (μ f : Ω → ℝ) (a : ℝ)
    (hnorm : ∑ x ∈ P, μ x = 1) :
    (∑ x ∈ P, ∑ y ∈ P, μ x * μ y * (f x - f y)^2) =
      2 * ((∑ x ∈ P, μ x * (f x - a)^2) - (∑ x ∈ P, μ x * (f x - a))^2) := by
  have hpoint (x y : Ω) :
      μ x * μ y * (f x - f y)^2 =
        (μ x * (f x - a)^2) * μ y + μ x * (μ y * (f y - a)^2) -
          (2 * (μ x * (f x - a))) * (μ y * (f y - a)) := by ring
  let S := ∑ y ∈ P, μ y * (f y - a)^2
  let T := ∑ y ∈ P, μ y * (f y - a)
  have hinner (x : Ω) :
      (∑ y ∈ P, μ x * μ y * (f x - f y)^2) =
        μ x * (f x - a)^2 + μ x * S - (2 * (μ x * (f x - a))) * T := by
    simp_rw [hpoint, sum_sub_distrib, sum_add_distrib, ← mul_sum, hnorm, mul_one, S, T]
  rw [sum_congr rfl (fun x _ => hinner x), sum_sub_distrib, sum_add_distrib]
  change S + (∑ x ∈ P, μ x * S) - (∑ x ∈ P, (2 * (μ x * (f x - a))) * T) =
    2 * (S - T^2)
  rw [← sum_mul, hnorm, one_mul, ← sum_mul, ← mul_sum]
  change S + S - (2 * T) * T = 2 * (S - T^2)
  ring

/-- Pairwise control on a conditional expectation bounds its jump
variance by the second moment of the weights about any fixed reference. -/
theorem exposure_variance_le (P : Finset Ω) (μ f w : Ω → ℝ) (C a : ℝ)
    (hC : 0 ≤ C) (hμ : ∀ x ∈ P, 0 ≤ μ x) (hnorm : ∑ x ∈ P, μ x = 1)
    (hLip : ∀ x ∈ P, ∀ y ∈ P, |f x - f y| ≤ C * |w x - w y|) :
    (∑ x ∈ P, μ x * (f x - (∑ y ∈ P, μ y * f y))^2) ≤
      C^2 * ∑ x ∈ P, μ x * (w x - a)^2 := by
  let m := ∑ x ∈ P, μ x * f x
  have hc : ∑ x ∈ P, μ x * (f x - m) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hnorm, one_mul]
    exact sub_self m
  have hpoint (x : Ω) (hx : x ∈ P) (y : Ω) (hy : y ∈ P) :
      μ x * μ y * (f x - f y)^2 ≤ C^2 * (μ x * μ y * (w x - w y)^2) := by
    have h := hLip x hx y hy
    have hp : 0 ≤ C * |w x - w y| := mul_nonneg hC (abs_nonneg _)
    have hsq := pow_le_pow_left₀ (abs_nonneg (f x - f y)) h 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    calc
      _ ≤ μ x * μ y * (C^2 * (w x - w y)^2) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg (hμ x hx) (hμ y hy))
      _ = _ := by ring
  have hsum := sum_le_sum (s := P) fun x hx => sum_le_sum (s := P) (hpoint x hx)
  simp_rw [← mul_sum] at hsum
  rw [pair_square_identity P μ f m hnorm, hc, zero_pow (by decide : 2 ≠ 0), sub_zero,
    pair_square_identity P μ w a hnorm] at hsum
  nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (∑ x ∈ P, μ x * (w x - a)))]

/-- Conditional exponential step with bounded jumps and a bound on the
conditional second moment. The bound is stated for the scaled jump. -/
theorem bounded_jump_exponential (P : Finset Ω) (μ jump : Ω → ℝ) (B variance : ℝ)
    (hB : 0 ≤ B) (hμ : ∀ x ∈ P, 0 ≤ μ x) (hnorm : ∑ x ∈ P, μ x = 1)
    (hcenter : ∑ x ∈ P, μ x * jump x = 0) (hjump : ∀ x ∈ P, |jump x| ≤ B)
    (hvar : (∑ x ∈ P, μ x * (jump x)^2) ≤ variance) :
    (∑ x ∈ P, μ x * Real.exp (jump x)) ≤ Real.exp ((1 + Real.exp B + B) * variance) := by
  let C := 1 + Real.exp B + B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ x ∈ P, μ x * (1 + jump x + C * (jump x)^2) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (exp_remainder_bound hB (hjump x hx))
        (hμ x hx)
    _ = 1 + C * ∑ x ∈ P, μ x * (jump x)^2 := by
      simp_rw [mul_add, mul_one, sum_add_distrib, hnorm, hcenter, add_zero]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ 1 + C * variance := add_le_add_right (mul_le_mul_of_nonneg_left hvar hC) 1
    _ ≤ _ := by linarith [Real.add_one_le_exp (C * variance)]

/-- Iteration of the conditional exponential step under a finite
transition law. Each kernel lands in the next set of histories. The
budget is the sum of the per-step deterministic variance bounds. -/
theorem exposure_exponential (P : ℕ → Finset Ω) (mass value : ℕ → Ω → ℝ)
    (kernel : ℕ → Ω → Ω → ℝ) (B : ℝ) (variance : ℕ → ℝ)
    (hB : 0 ≤ B)
    (hmass : ∀ j x, x ∈ P j → 0 ≤ mass j x)
    (hinit : (∑ x ∈ P 0, mass 0 x * Real.exp (value 0 x)) ≤ 1)
    (hkernel : ∀ j x y, x ∈ P j → y ∈ P (j + 1) → 0 ≤ kernel j x y)
    (hnorm : ∀ j x, x ∈ P j → ∑ y ∈ P (j + 1), kernel j x y = 1)
    (hpropagate : ∀ j y, y ∈ P (j + 1) →
      mass (j + 1) y = ∑ x ∈ P j, mass j x * kernel j x y)
    (hcenter : ∀ j x, x ∈ P j →
      ∑ y ∈ P (j + 1), kernel j x y * (value (j + 1) y - value j x) = 0)
    (hjump : ∀ j x y, x ∈ P j → y ∈ P (j + 1) → |value (j + 1) y - value j x| ≤ B)
    (hvariance : ∀ j x, x ∈ P j →
      (∑ y ∈ P (j + 1), kernel j x y * (value (j + 1) y - value j x)^2) ≤ variance j)
    (n : ℕ) :
    (∑ x ∈ P n, mass n x * Real.exp (value n x)) ≤
      Real.exp ((1 + Real.exp B + B) * ∑ j ∈ range n, variance j) := by
  let C := 1 + Real.exp B + B
  induction n with
  | zero => simpa using hinit
  | succ j ih =>
    have hstep (x : Ω) (hx : x ∈ P j) :
        (∑ y ∈ P (j + 1), kernel j x y *
          Real.exp (value (j + 1) y - value j x)) ≤ Real.exp (C * variance j) :=
      bounded_jump_exponential _ _ _ B (variance j) hB (fun y hy => hkernel j x y hx hy)
        (hnorm j x hx) (hcenter j x hx) (fun y hy => hjump j x y hx hy) (hvariance j x hx)
    calc
      _ = ∑ x ∈ P j, (mass j x * Real.exp (value j x)) *
          ∑ y ∈ P (j + 1), kernel j x y * Real.exp (value (j + 1) y - value j x) := by
        calc
          _ = ∑ y ∈ P (j + 1), ∑ x ∈ P j,
              (mass j x * kernel j x y) * Real.exp (value (j + 1) y) := by
            refine sum_congr rfl fun y hy => ?_
            rw [hpropagate j y hy, sum_mul]
          _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun x _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun y _ => ?_
            rw [← mul_mul_mul_comm, ← Real.exp_add, add_sub_cancel]
      _ ≤ ∑ x ∈ P j, (mass j x * Real.exp (value j x)) * Real.exp (C * variance j) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hstep x hx)
          (mul_nonneg (hmass j x hx) (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [← sum_mul, sum_range_succ, mul_add, Real.exp_add]
        exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le

/-- The finite second-moment reduction in §25.3(b). The bound on the
centred log moment at parameter two is supplied by the exposure argument. -/
theorem likelihood_second_moment (P : Finset Ω) (μ L : Ω → ℝ) (V : ℝ)
    (hμ : ∀ x ∈ P, 0 ≤ μ x) (hnorm : ∑ x ∈ P, μ x = 1)
    (hcenter : ∑ x ∈ P, μ x * L x = 0)
    (hmgf : (∑ x ∈ P, μ x * Real.exp (2 * L x)) ≤ Real.exp V) :
    (∑ x ∈ P, μ x * (normalizedLikelihood P μ L x - 1)^2) ≤ Real.exp V - 1 := by
  let Z := ∑ x ∈ P, μ x * Real.exp (L x)
  have hZ : 1 ≤ Z := by
    have h := sum_le_sum (s := P) fun x hx => mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (L x)) (hμ x hx)
    simpa only [mul_add, mul_one, sum_add_distrib, hcenter, hnorm, zero_add] using h
  have hZpos : 0 < Z := by linarith
  have hmass : ∑ x ∈ P, μ x * normalizedLikelihood P μ L x = 1 := by
    simp only [normalizedLikelihood, ← mul_div_assoc, ← sum_div]
    exact div_self hZpos.ne'
  have h2 : (∑ x ∈ P, μ x * normalizedLikelihood P μ L x ^ 2) ≤ Real.exp V := by
    have he (x : Ω) : Real.exp (L x) ^ 2 = Real.exp (2 * L x) := by
      rw [two_mul, Real.exp_add, pow_two]
    simp only [normalizedLikelihood, div_pow, he, ← mul_div_assoc, ← sum_div]
    change (∑ x ∈ P, μ x * Real.exp (2 * L x)) / Z^2 ≤ _
    rw [div_le_iff₀ (show 0 < Z^2 by positivity)]
    exact hmgf.trans (le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith))
  have hid (x : Ω) :
      μ x * (normalizedLikelihood P μ L x - 1)^2 =
        μ x * normalizedLikelihood P μ L x ^ 2 -
          2 * (μ x * normalizedLikelihood P μ L x) + μ x := by ring
  simp_rw [hid, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmass, hnorm]
  linarith

/-- Finite change-of-law estimate for a failure event. -/
theorem tilted_failure_le (P : Finset Ω) (F : Ω → Prop) [DecidablePred F]
    (μ Λ : Ω → ℝ) (hμ : ∀ x ∈ P, 0 ≤ μ x) :
    (∑ x ∈ P.filter F, μ x * Λ x) ≤ (∑ x ∈ P.filter F, μ x) +
      Real.sqrt (∑ x ∈ P.filter F, μ x) * Real.sqrt (∑ x ∈ P, μ x * (Λ x - 1)^2) := by
  let Q := P.filter F
  have hs (x : Ω) (hx : x ∈ Q) : (Real.sqrt (μ x))^2 = μ x :=
    Real.sq_sqrt (hμ x (mem_filter.mp hx).1)
  have hC := Real.sum_mul_le_sqrt_mul_sqrt Q (fun x => Real.sqrt (μ x))
    (fun x => Real.sqrt (μ x) * (Λ x - 1))
  have hleft (x : Ω) (hx : x ∈ Q) :
      Real.sqrt (μ x) * (Real.sqrt (μ x) * (Λ x - 1)) = μ x * (Λ x - 1) := by
    rw [← mul_assoc, ← pow_two, hs x hx]
  have hright (x : Ω) (hx : x ∈ Q) :
      (Real.sqrt (μ x) * (Λ x - 1))^2 = μ x * (Λ x - 1)^2 := by
    rw [mul_pow, hs x hx]
  rw [sum_congr rfl hleft, sum_congr rfl hs, sum_congr rfl hright] at hC
  have hbound : (∑ x ∈ Q, μ x * (Λ x - 1)^2) ≤ ∑ x ∈ P, μ x * (Λ x - 1)^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ =>
      mul_nonneg (hμ x hx) (sq_nonneg _)
  change (∑ x ∈ Q, μ x * Λ x) ≤ _
  have hsum : (∑ x ∈ Q, μ x * (Λ x - 1)) = (∑ x ∈ Q, μ x * Λ x) - ∑ x ∈ Q, μ x := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [hsum] at hC
  exact sub_le_iff_le_add'.mp (hC.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) (Real.sqrt_nonneg _)))

end WindowTree
