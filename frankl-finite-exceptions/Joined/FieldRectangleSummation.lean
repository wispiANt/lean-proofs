module

public import Joined.RoundingFieldBudget

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- A sum of rectangle field envelopes controls evaluation at any
two choices in the rectangle. Their dependence on the orders and
on private variables can be arbitrary. -/
theorem finite_field_rectangle_selection {Ω J H : Type*} [Fintype Ω] [Nonempty Ω]
    [Fintype J] (F : J → Ω → H → ℝ) (base x y : Ω → H)
    (C : ℝ) (hC : 0 ≤ C) (a : J → ℝ) (A : J → Ω → ℝ)
    (hx : ∀ j o, |F j o (x o)-F j o (base o)| ≤ A j o)
    (hy : ∀ j o, |F j o (y o)-F j o (base o)| ≤ A j o)
    (hE : ∀ j, Real.sqrt (𝔼 o : Ω, (A j o)^2) ≤ C*a j) :
    Real.sqrt (𝔼 o : Ω, ((∑ j, F j o (x o))-(∑ j, F j o (y o)))^2) ≤
      2*C*(∑ j, a j) := by
  have hBound (o : Ω) :
      |(∑ j, F j o (x o))-(∑ j, F j o (y o))| ≤ 2*(∑ j, A j o) := by
    rw [← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    calc
      _ ≤ |F j o (x o)-F j o (base o)| + |F j o (y o)-F j o (base o)| := (abs_sub_le (F j o (x o)) (F j o (base o)) (F j o (y o))).trans_eq (by rw [abs_sub_comm (F j o (base o))])
      _ ≤ _ := (add_le_add (hx j o) (hy j o)).trans_eq (by ring)
  have hSq (o : Ω) :
      ((∑ j, F j o (x o))-(∑ j, F j o (y o)))^2 ≤ 4*(∑ j, A j o)^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (hBound o) 2
    rw [sq_abs,mul_pow] at H
    norm_num only at H
    exact H
  have h := finite_field_envelope_norm A a C 0 hC (le_refl 0) hE
  simp only [zero_add] at h
  refine (Real.sqrt_le_sqrt (expect_le_expect fun o _ => hSq o)).trans ?_
  rw [← mul_expect,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end WindowRanks
