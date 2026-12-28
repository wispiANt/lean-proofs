module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Joined.CrossingAtoms

@[expose] public section

open Finset

namespace WindowRanks

def boolCount (b : Bool) : ℝ := if b then 1 else 0

/-- Conditional product-Bernoulli moment bound for one column of the
partner bridge. The rates may differ from row to row. -/
theorem centered_column_mgf (q : ℕ) (p : Fin q → ℝ) (t : ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (ht : |t| ≤ 1) :
    (∑ e : Fin q → Bool,
      (∏ i, if e i then p i else 1 - p i) *
      Real.exp (t * ∑ i, (boolCount (e i) - p i))) ≤
      Real.exp (t^2 * ∑ i, p i) := by
  classical
  let W (i : Fin q) (e : Bool) :=
    (if e then p i else 1 - p i) * Real.exp (t * (boolCount e - p i))
  have hsum (i : Fin q) : (∑ e : Bool, W i e) = Real.exp (bernoulliLogMGF (p i) t) := by
    rw [Fintype.sum_bool]
    unfold W boolCount bernoulliLogMGF
    simp only [Bool.false_eq_true, ite_false, ite_true, sub_eq_add_neg, zero_add]
    rw [Real.exp_log]
    · ring
    · have hh := hp i
      by_cases hz : p i = 0
      · simp [hz]
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (by linarith [hh.2]) (Real.exp_nonneg _))
          (mul_pos (lt_of_le_of_ne hh.1 (Ne.symm hz)) (Real.exp_pos _))
  calc
    _ = ∑ e : Fin q → Bool, ∏ i, W i (e i) := by
      apply sum_congr rfl
      intro e _
      rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
    _ = ∏ i, ∑ e : Bool, W i e := (Fintype.prod_sum W).symm
    _ = Real.exp (∑ i, bernoulliLogMGF (p i) t) := by
      rw [Real.exp_sum]
      exact prod_congr rfl fun i _ => hsum i
    _ ≤ _ := Real.exp_le_exp.mpr (by
      rw [mul_sum]
      exact sum_le_sum fun i _ =>
        (bernoulliLogMGF_bounds (p i) t (hp i) ht).2.trans_eq (mul_comm _ _))

/-- Increment identity for the remaining-fraction martingale. The
conditional mean of the new column is the number still to be exposed
divided by the number of columns remaining. -/
theorem bridge_increment (M y count next total : ℝ) (hy : y + 1 < M) (hM : 0 < M) :
    (count + next - (total / M) * (y + 1)) * M / (M - y - 1) -
        (count - (total / M) * y) * M / (M - y) =
      M / (M - y - 1) * (next - (total - count) / (M - y)) := by
  have hy' : 0 < M - y := by linarith
  have hz : 0 < M - y - 1 := by linarith
  field_simp
  ring

end WindowRanks
