module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

/-- The ranks below the clip and above -k contribute a fixed fraction
of k times the rejection probability at -k. -/
theorem negative_tail_gap (M k : ℕ) (hM : 2*M ≤ k)
    (w d : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hdk : 0 ≤ d k)
    (hw : ∀ j ∈ Icc M k, c ≤ w j) (hd : ∀ j ∈ Icc M k, d k ≤ d j) :
    (c/2) * k * d k ≤ ∑ j ∈ Icc M k, w j * d j := by
  have hcount : (k : ℝ)/2 ≤ (Icc M k).card := by
    rw [Nat.card_Icc]
    have h₁ : k ≤ 2*(k+1-M) := by omega
    have h₂ : (k : ℝ) ≤ 2*((k+1-M : ℕ) : ℝ) := by exact_mod_cast h₁
    linarith
  calc
    _ ≤ ((Icc M k).card : ℝ) * (c*d k) := by
      nlinarith only [mul_le_mul_of_nonneg_right hcount (mul_nonneg hc hdk)]
    _ = ∑ _j ∈ Icc M k, c*d k := by simp
    _ ≤ _ := sum_le_sum fun j hj => mul_le_mul (hw j hj) (hd j hj) hdk (hc.trans (hw j hj))

/-- Convert weighted rank mass balance into an inequality for the clipped
mean. The normalization puts central rank weight equal to one. Positive
indices start at 1 and negative indices start at 0. -/
theorem clipped_rank_mass_balance (M L : ℕ) (weightPositive weightNegative accept reject : ℕ → ℝ)
    (upperTail lowerTail H : ℝ)
    (haccept : ∀ i ∈ range L, 0 ≤ accept (i+1))
    (hreject : ∀ i ∈ range M, 0 ≤ reject i)
    (hpositive : ∀ i ∈ range L, weightPositive (i+1) ≤ 1+H*(i+1))
    (hnegative : ∀ i ∈ range M, 1-H*i ≤ weightNegative i)
    (hbalance : (∑ i ∈ range M, weightNegative i * reject i) + lowerTail ≤
      (∑ i ∈ range L, weightPositive (i+1) * accept (i+1)) + upperTail) :
    lowerTail ≤ (∑ i ∈ range L, accept (i+1)) - (∑ i ∈ range M, reject i) + upperTail +
      H*((∑ i ∈ range L, (i+1)*accept (i+1)) + (∑ i ∈ range M, (i : ℝ)*reject i)) := by
  have hp := sum_le_sum (s := range L) (fun i hi =>
    mul_le_mul_of_nonneg_right (hpositive i hi) (haccept i hi))
  have hn := sum_le_sum (s := range M) (fun i hi =>
    mul_le_mul_of_nonneg_right (hnegative i hi) (hreject i hi))
  simp only [add_mul, one_mul, sum_add_distrib, mul_assoc, ← mul_sum] at hp
  simp only [sub_mul, one_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at hn
  simp only [mul_add, add_mul, one_mul, sum_add_distrib]
  linarith

/-- Assemble the scalar recurrence from the mass comparison, the
positive tail and moment bounds and the clipped tree estimate. -/
theorem clipped_rejection_recurrence (k : ℕ) (d μ U Epos Eneg A γ H B tail : ℝ)
    (hbalance : (k : ℝ)*d ≤ 4*(μ+U+H*(Epos+Eneg)))
    (hμ : μ ≤ A + γ) (hU : U ≤ tail) (hpos : H*Epos ≤ B) :
    (k : ℝ)*d ≤ 4*(A+B+tail) + 4*γ + 4*H*Eneg := by
  linarith

end WindowTree
