module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- Summing a dyadically decaying tail costs the initial scale times
a bounded geometric factor, uniformly in the outer clip. -/
theorem rounding_dyadic_tail_sum (B D : ℕ) (a : ℕ → ℝ) (C t : ℝ)
    (hC : 0 ≤ C) (ht : t ∈ Set.Ico 0 (1/2 : ℝ))
    (hInit : ∀ j < B, a j ≤ 1)
    (hTail : ∀ d < D, ∀ j ∈ Ico (B*2^d) (B*2^(d+1)), a j ≤ C*t^d) :
    (∑ j ∈ range (B*2^D), a j) ≤ (B : ℝ)*(1+C/(1-2*t)) := by
  have hPow (d : ℕ) : B*2^d ≤ B*2^(d+1) := by
    rw [pow_succ,← mul_assoc]
    omega
  have hStep (d : ℕ) (hd : d < D) :
      (∑ j ∈ Ico (B*2^d) (B*2^(d+1)), a j) ≤ (B : ℝ)*C*(2*t)^d := by
    have H := sum_le_sum (hTail d hd)
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,
      show B*2^(d+1)-B*2^d = B*2^d by rw [pow_succ,← mul_assoc]; omega] at H
    push_cast at H
    rw [mul_pow]
    convert H using 1 <;> ring
  have hMain (d : ℕ) (hd : d ≤ D) :
      (∑ j ∈ range (B*2^d), a j) ≤ (B : ℝ)+(B : ℝ)*C*∑ j ∈ range d, (2*t)^j := by
    induction d with
    | zero =>
      have hx := sum_le_sum (s := range B) (fun j hj => hInit j (mem_range.mp hj))
      simpa only [pow_zero,mul_one,range_zero,sum_empty,mul_zero,add_zero,
        sum_const,nsmul_eq_mul,card_range] using hx
    | succ d ih =>
      rw [sum_range_succ,mul_add,← add_assoc]
      rw [← sum_range_add_sum_Ico _ (hPow d)]
      exact add_le_add (ih (by omega)) (hStep d (by omega))
  refine (hMain D le_rfl).trans ?_
  have hOne : 0 < 1-2*t := by linarith [ht.2]
  have hGeom : (∑ j ∈ range D, (2*t)^j) ≤ 1/(1-2*t) := by
    apply (le_div_iff₀ hOne).mpr
    have hExact (m : ℕ) : (∑ j ∈ range m, (2*t)^j)*(1-2*t) = 1-(2*t)^m := by
      induction m with
      | zero => simp
      | succ D ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring
    rw [hExact D]
    have hP : 0 ≤ (2*t)^D := pow_nonneg (mul_nonneg (by norm_num) ht.1) _
    linarith
  calc
    _ ≤ (B : ℝ)+(B : ℝ)*C*(1/(1-2*t)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hGeom (mul_nonneg (Nat.cast_nonneg B) hC)) _
    _ = _ := by ring

end WindowRanks
