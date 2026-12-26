module
public import MCycles.Six.Bound6
public import Mathlib.Algebra.Order.Chebyshev
@[expose] public section
namespace SixGap
open Finset Matrix
section
variable {V : Type*} [Fintype V]
theorem ord_nonneg : 0 ≤ ord V := Nat.cast_nonneg _
theorem sg_nonneg (A : Matrix V V ℚ) : 0 ≤ sg A := sum_nonneg fun _ _ => sq_nonneg _
theorem tau_nonneg (A : Matrix V V ℚ) : 0 ≤ tau A := sum_nonneg fun _ _ => sq_nonneg _
theorem sg_eq_zero (A : Matrix V V ℚ) : sg A = 0 ↔ ∀ i, rs A i = 0 := by
  rw [sg, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp

end

/-- The adjacency matrix in terms of the sign matrix. -/
theorem arc_two {V : Type*} [Fintype V] (T : Tournament V) (i j : V) [Decidable (T.arc i j)]
    [Decidable (i = j)] :
    2 * (if T.arc i j then (1 : ℚ) else 0) = 1 - (if i = j then 1 else 0) + sgn T i j := by
  have h1 := T.irrefl i
  by_cases e : i = j
  · subst e; simp [sgn, h1]
  · have := T.oneArc i j e
    simp only [sgn, ite_eq_right e]
    split_ifs <;> first | (exfalso; tauto) | norm_num

end SixGap
