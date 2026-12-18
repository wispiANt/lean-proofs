module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace ThreeWise

variable {A B C q : ℝ}

private theorem descending (hq : 0 < q) (hq' : q ≤ 1/4) (ha : 0 ≤ A)
    (e : ℕ → ℝ) (h : ∀ i, e i ≤ A*q^i) (m : ℕ) :
    (1-q) * (∑ i ∈ range m, e i) ≤ A := by
  induction m generalizing e A with
  | zero => simpa using ha
  | succ m ih =>
    have t := ih (mul_nonneg ha hq.le) (fun i => e (i+1))
      (fun i => (h (i+1)).trans_eq (by rw [pow_succ]; ring))
    rw [sum_range_succ']
    have h0 : e 0 ≤ A := by simpa using h 0
    linarith only [t,mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-q by linarith)]

/-- An elementary induction for the minimum of two geometric bounds.
A is the initial decreasing bound, B the initial increasing bound.
When 2C < A we spend at most C/4 and recurse with 2C/3. -/
theorem geometric (hq : 0 < q) (hq' : q ≤ 1/4)
    (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 ≤ C) (h : A^2*B ≤ C^3)
    (e : ℕ → ℝ) (hd : ∀ i, e i ≤ A*q^i) (hu : ∀ i, e i ≤ B/q^i) (m : ℕ) :
    (1-q) * (∑ i ∈ range m, e i) ≤ C := by
  induction m generalizing A B C e with
  | zero => simpa using hc
  | succ m ih =>
    by_cases he : A ≤ C
    · exact (descending hq hq' ha.le e hd _).trans he
    have ht (i : ℕ) : e (i+1) ≤ A*q*q^i :=
      (hd (i+1)).trans_eq (by rw [pow_succ]; ring)
    have h0 : e 0 ≤ B := by simpa using hu 0
    have hq0 : 0 ≤ 1-q := by linarith
    rw [sum_range_succ']
    by_cases hs : A ≤ 2*C
    · have tail := descending hq hq' (mul_nonneg ha.le hq.le) (fun i => e (i+1)) ht m
      have mid : A*q + (1-q)*B ≤ C := by
        apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
        have aux : 0 ≤ (1-q)*(A*C+C^2)-q*A^2 := by
          have hh : A^2 ≤ 2*(A*C+C^2) := by nlinarith
          linarith only [mul_le_mul_of_nonneg_left hh hq.le,
            mul_le_mul_of_nonneg_right hq' (show 0 ≤ A*C+C^2 by positivity),
            show 0 ≤ A*C+C^2 by positivity]
        linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge he)) aux,
          mul_le_mul_of_nonneg_left h hq0]
      linarith only [tail,mid,mul_le_mul_of_nonneg_left h0 hq0]
    have step : (A*q)^2*(B/q) ≤ (2*C/3)^3 := by
      rw [show (A*q)^2*(B/q) = A^2*B*q by field_simp]
      linarith only [mul_le_mul_of_nonneg_right h hq.le,
        mul_le_mul_of_nonneg_left hq' (show 0 ≤ C^3 by positivity),
        show 0 ≤ C^3 by positivity]
    have tail := ih (mul_pos ha hq) (div_nonneg hb hq.le) (by positivity) step
      (fun i => e (i+1)) ht (fun i => (hu (i+1)).trans_eq (by
        rw [pow_succ,div_mul_eq_div_div_swap]))
    have small : B ≤ C/4 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
      linarith only [h,mul_le_mul_of_nonneg_right (show 4*C^2 ≤ A^2 by nlinarith) hc]
    linarith only [tail,mul_le_mul_of_nonneg_left h0 hq0,small,hc,mul_nonneg hq.le hb]

/-- Section 5 with s = i+1. A cubic hypothesis avoids choosing a real cube root. -/
theorem geometric_charge {c d R : ℝ} (hq : 0 < q) (hq' : q ≤ 1/4)
    (hc : 0 < c) (hd : 0 ≤ d) (hr : 0 ≤ R) (hr' : c*(11/5) ≤ R^3) (m : ℕ) :
    (1-q) * (∑ i ∈ range m, min (c*q^(i+2)) ((11/5)/c*d^3/q^(i+1))) ≤ d*R*q := by
  apply geometric (A := c*q^2) (B := (11/5)/c*d^3/q) hq hq'
    (by positivity) (by positivity) (by positivity)
  · rw [show (c*q^2)^2*((11/5)/c*d^3/q) = c*(11/5)*(d^3*q^3) by field_simp]
    exact (mul_le_mul_of_nonneg_right hr' (by positivity)).trans_eq (by ring)
  · intro i
    exact (min_le_left _ _).trans_eq (by rw [pow_add]; ring)
  · intro i
    exact (min_le_right _ _).trans_eq (by rw [pow_succ q,div_mul_eq_div_div_swap])

end ThreeWise
