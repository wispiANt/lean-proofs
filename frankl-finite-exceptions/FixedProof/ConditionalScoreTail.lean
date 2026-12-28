module

public import Joined.LastTools.Defs
public import Joined.LastTools.Esymm
public import Joined.LastTools.Slice
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic
public import Joined.LastTools.Moments

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Last

section
variable {α : Type*} [DecidableEq α]

/-- Removing a terminal side set translates the mean of a remaining
uniform sample by the sample fraction times the removed side score.
The exponential bound keeps this shift distinct from the variance. -/
theorem complement_score_tail {I X : Finset α} {c : α → ℝ} {k : ℕ}
    (hX : X ⊆ I) (hk : k ≤ (I \ X).card)
    (center : ∑ x ∈ I, c x = 0)
    {M A V Y : ℝ} (M0 : 0 ≤ M) (coord : ∀ x ∈ I, |c x| ≤ M)
    (bias : (k : ℝ) / (I \ X).card * |∑ x ∈ X, c x| ≤ A)
    (proxy : (k : ℝ) / (I \ X).card * ∑ x ∈ I, c x ^ 2 ≤ V) :
    sprob (I \ X) k (fun H => Y ≤ |∑ x ∈ H, c x|) ≤
      2 * Real.exp (A - Y + V * Real.exp (2 * M)) := by
  classical
  let R := I \ X
  by_cases hR : R.Nonempty
  · let μ := (∑ x ∈ R, c x) / R.card
    let g := fun x => c x - μ
    have R0 : (0 : ℝ) < R.card := by exact_mod_cast card_pos.mpr hR
    have avgEq : μ * R.card = ∑ x ∈ R, c x := div_mul_cancel₀ _ R0.ne'
    have part : ∑ x ∈ R, c x = -(∑ x ∈ X, c x) := by
      have E := sum_sdiff hX (f := c)
      change (∑ x ∈ R, c x) + (∑ x ∈ X, c x) = _ at E
      linarith only [E, center]
    have mean : |(k : ℝ) * μ| ≤ A := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      dsimp [μ]
      rw [abs_div, abs_of_pos R0, ← mul_div_assoc, mul_div_right_comm, part, abs_neg]
      exact bias
    have all : ∀ x ∈ R, |c x| ≤ M := fun x hx => coord x (mem_sdiff.mp hx).1
    have μM : |μ| ≤ M := by
      rw [abs_div, abs_of_pos R0, div_le_iff₀ R0]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa only [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum all
    have gc : ∑ x ∈ R, g x = 0 := by
      simp [g, sum_sub_distrib, nsmul_eq_mul, mul_comm (R.card : ℝ) μ, avgEq]
    have coord' (x : α) (hx : x ∈ R) : |g x| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith only [all x hx, μM])
    have var : (∑ x ∈ R, g x ^ 2) ≤ ∑ x ∈ I, c x ^ 2 := by
      have h : (∑ x ∈ R, g x ^ 2) = (∑ x ∈ R, c x ^ 2) - (R.card : ℝ) * μ ^ 2 := by
        have step (x : α) : g x ^ 2 = c x ^ 2 - 2 * μ * c x + μ ^ 2 := by dsimp [g]; ring
        simp_rw [step]
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← avgEq]
        ring
      rw [h]
      refine (sub_le_self _ (by positivity)).trans ?_
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)
    have var' : (k : ℝ) / R.card * ∑ x ∈ R, g x ^ 2 ≤ V :=
      (mul_le_mul_of_nonneg_left var (by positivity)).trans proxy
    have absLaw :
        sprob R k (fun H => Y ≤ |∑ x ∈ H, c x|) ≤
          sprob R k (fun H => Y - A ≤ ∑ x ∈ H, g x ∨ Y - A ≤ -(∑ x ∈ H, g x)) := by
      apply sprob_mono
      intro H _ hcard hY
      have e : (∑ x ∈ H, c x) = (∑ x ∈ H, g x) + (k : ℝ) * μ := by
        simp [g, sum_sub_distrib, nsmul_eq_mul, hcard]
      rw [e] at hY
      have h' := (abs_add_le (∑ x ∈ H, g x) ((k : ℝ) * μ))
      exact le_abs.mp (by linarith only [hY, h', mean])
    have expTail (sign : ℝ) (hs : |sign| = 1) :
        sprob R k (fun H => Y - A ≤ sign * ∑ x ∈ H, g x) ≤
          Real.exp (A - Y + V * Real.exp (2 * M)) := by
      refine (sprob_le_of_le (f := fun H => Real.exp (sign * ∑ x ∈ H, g x))
        (Real.exp_pos (Y - A)) (fun _ _ _ => (Real.exp_pos _).le)
        (fun _ _ _ hh => Real.exp_le_exp.mpr hh)).trans ?_
      rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
      refine (smean_exp_linear hk gc coord' sign).trans (Real.exp_le_exp.mpr ?_)
      have sign2 : sign ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
      rw [sign2, hs, one_mul, one_mul, mul_assoc]
      linarith only [mul_le_mul_of_nonneg_right var' (Real.exp_pos (2 * M)).le]
    have p := expTail 1 (by norm_num)
    have q := expTail (-1) (by norm_num)
    exact absLaw.trans ((sprob_or_le _ _ _).trans (by
      simp only [one_mul, neg_one_mul] at p q
      linarith only [p, q]))
  · have Rempty : R = ∅ := not_nonempty_iff_eq_empty.mp hR
    have k0 : k = 0 := by simpa [R, Rempty] using hk
    have A0 : 0 ≤ A := by simpa [k0] using bias
    have V0 : 0 ≤ V := by simpa [k0] using proxy
    by_cases hY : Y ≤ 0
    · have rhs : 1 ≤ Real.exp (A - Y + V * Real.exp (2 * M)) := by
        apply Real.one_le_exp
        linarith only [A0, hY, mul_nonneg V0 (Real.exp_pos (2 * M)).le]
      have h := sprob_le_one hk (fun H => Y ≤ |∑ x ∈ H, c x|)
      linarith only [h, rhs]
    · change sprob R k _ ≤ _
      simp only [Rempty, k0, sprob, smean, powersetCard_zero, expect_singleton, sum_empty, abs_zero, ite_eq_right hY]
      positivity

end

end Last
