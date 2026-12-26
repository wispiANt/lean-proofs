module

public import MCycles.Six.Bound6

@[expose] public section

/-!
# Small even orders

At orders 8 and 10 every score difference is odd, so `σ ≥ n`, and `tr M (M - 21/2)² ≥ 0` suffices.
-/

namespace SixGap
open Finset Matrix
open scoped Classical

variable {V : Type*} [Fintype V]

/-- `s i` is twice the out-degree minus `n - 1`. -/
theorem rs_out (T : Tournament V) (i : V) :
    rs (sgn T) i = 2 * ({w | T.arc i w}.ncard : ℚ) - (ord V - 1) := by
  have e : ∀ w, sgn T i w = 2 * (if T.arc i w then 1 else 0) - (1 - if i = w then 1 else 0) := by
    intro w; rw [← arc_ind]; simp only [bOf]; ring
  rw [ncard_sum, rs]
  simp only [e, sum_sub_distrib, ← mul_sum, IsSkew.sum_one, sum_ite_eq, mem_univ, ite_true]

theorem sg_even (T : Tournament V) (h : Even (Fintype.card V)) : ord V ≤ sg (sgn T) := by
  rw [← IsSkew.sum_one, sg]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨k, hk⟩ := h
  have e : rs (sgn T) i = ((2 * ({w | T.arc i w}.ncard : ℤ) - (k + k - 1) : ℤ) : ℚ) := by
    rw [rs_out, ord, hk]; push_cast; ring
  rw [e]
  have : (1 : ℤ) ≤ (2 * ({w | T.arc i w}.ncard : ℤ) - (k + k - 1)) ^ 2 := by
    have : 2 * ({w | T.arc i w}.ncard : ℤ) - (k + k - 1) ≠ 0 := by omega
    have := sq_nonneg (2 * ({w | T.arc i w}.ncard : ℤ) - (k + k - 1))
    have : (2 * ({w | T.arc i w}.ncard : ℤ) - (k + k - 1)) ^ 2 ≠ 0 := by positivity
    omega
  exact_mod_cast this

/-- At orders 8 and 10 the bound is strict. -/
theorem even_small (T : Tournament V) (h : Fintype.card V = 8 ∨ Fintype.card V = 10) :
    384 * (T.cycleCount 6 : ℚ) <
      (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V ^ 2 - 6 * ord V + 3) := by
  have ev : Even (Fintype.card V) := by rcases h with h | h <;> rw [h] <;> decide
  have a := sg_even T ev
  have b : 7 ≤ ord V := by rcases h with h | h <;> simp only [ord, h] <;> norm_num
  have c := (sgn_isSkew T).small_deficit b
  have d := (sgn_isSkew T).sg_le
  rw [← six_gap T] at c
  rcases h with h | h <;> simp only [ord, h] at a c d ⊢ <;> norm_num at a c d ⊢ <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr d)]

end SixGap
