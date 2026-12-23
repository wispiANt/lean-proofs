module

public import ArStar.Tail
public import ArStar.Cascade

@[expose] public section

/-! Integer tests for `r = 37, 39, …, 57` complete the bound for all odd `r ≥ 37`. -/

namespace ArStar

open Finset


/-- Each summand uses its integer quotient plus one. -/
def midTest (k : ℕ) : Bool :=
  decide (((∑ u ∈ Icc 1 (2 * k), (cf (2 * k + 1) u * (u + 1) / cf (u + (2 * k + 2 - u) / 2) u + 1)) +
    (2 * k + 1)) * (4 * k ^ 2 * (k + 2)) ≤ 3 * cf (2 * k) (k - 1))

theorem odd_mid {k : ℕ} (hk : 3 ≤ k) (h : midTest k = true) : Bound (2 * k + 1) := by
  have h := of_decide_eq_true h
  refine odd_simple hk ?_
  rw [cf_eq (by omega : k - 1 ≤ 2 * k)] at h
  have h1 : SZ k ≤ ((∑ u ∈ Icc 1 (2 * k),
      (cf (2 * k + 1) u * (u + 1) / cf (u + (2 * k + 2 - u) / 2) u + 1) : ℕ) : ℚ) := by
    unfold SZ
    rw [Nat.cast_sum]
    refine sum_le_sum fun u hu => ?_
    rw [mem_Icc] at hu
    rw [cf_eq (by omega : u ≤ 2 * k + 1), cf_eq (by omega : u ≤ u + (2 * k + 2 - u) / 2)]
    unfold zS
    have hp := Nat.choose_pos (show u ≤ u + (2 * k + 2 - u) / 2 by omega)
    have hp' : (0 : ℚ) < (u + (2 * k + 2 - u) / 2).choose u := by exact_mod_cast hp
    rw [← mul_div_assoc, div_le_iff₀ hp']
    have := Nat.lt_div_mul_add (a := (2 * k + 1).choose u * (u + 1)) hp
    have h2 : (2 * k + 1).choose u * (u + 1) ≤
        ((2 * k + 1).choose u * (u + 1) / (u + (2 * k + 2 - u) / 2).choose u + 1) *
          (u + (2 * k + 2 - u) / 2).choose u := by
      rw [add_mul, one_mul]; exact this.le
    exact_mod_cast h2
  have h2 : ((((∑ u ∈ Icc 1 (2 * k),
      (cf (2 * k + 1) u * (u + 1) / cf (u + (2 * k + 2 - u) / 2) u + 1)) + (2 * k + 1)) *
      (4 * k ^ 2 * (k + 2)) : ℕ) : ℚ) ≤ ((3 * (2 * k).choose (k - 1) : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at h2 h1
  refine le_trans ?_ h2
  gcongr

theorem odd_18_28 {k : ℕ} (h1 : 18 ≤ k) (h2 : k ≤ 28) : Bound (2 * k + 1) := by
  refine odd_mid (by omega) ?_
  interval_cases k <;> decide +kernel

theorem odd_ge_37 {k : ℕ} (h : 18 ≤ k) : Bound (2 * k + 1) := by
  rcases Nat.lt_or_ge k 29 with h1 | h1
  · exact odd_18_28 h (by omega)
  · exact odd_large h1

end ArStar
