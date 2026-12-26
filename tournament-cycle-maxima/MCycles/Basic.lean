module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Sign matrices

`A` is skew with entries `± 1` off the diagonal. No condition on the row sums.
`mM A = - A ^ 2 = A * Aᵀ` and `dE A = mM A - n + J`. The two defects are `sig A` (squared row sums)
and `ee A` (squared entries of `dE A`).
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- Sign matrices of tournaments. -/
structure IsSgn (A : Matrix V V ℝ) : Prop where
  diag : ∀ i, A i i = 0
  skew : ∀ i j, A j i = -A i j
  sq : ∀ i j, i ≠ j → A i j * A i j = 1

/-- The order as a real number. -/
def oo (V : Type*) [Fintype V] : ℝ := (Fintype.card V : ℝ)
/-- Row sums. -/
def rs (A : Matrix V V ℝ) (i : V) : ℝ := ∑ j, A i j
def sig (A : Matrix V V ℝ) : ℝ := ∑ i, rs A i ^ 2
def mM (A : Matrix V V ℝ) : Matrix V V ℝ := -(A * A)
def dE (A : Matrix V V ℝ) : Matrix V V ℝ := fun i j => mM A i j - (if i = j then oo V else 0) + 1
def ee (A : Matrix V V ℝ) : ℝ := ∑ i, ∑ j, dE A i j ^ 2

theorem sig_nonneg (A : Matrix V V ℝ) : 0 ≤ sig A := sum_nonneg fun _ _ => sq_nonneg _
theorem ee_nonneg (A : Matrix V V ℝ) : 0 ≤ ee A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
theorem oo_nonneg : 0 ≤ oo V := by unfold oo; positivity

/-- A real number that is an integer satisfies `|z| ≤ z ^ 2`. -/
theorem abs_le_sq_of_int {x : ℝ} (h : ∃ z : ℤ, x = z) : |x| ≤ x ^ 2 := by
  obtain ⟨z, rfl⟩ := h
  have : |z| ≤ z ^ 2 := by
    rcases eq_or_ne z 0 with e | e
    · simp [e]
    · have := Int.one_le_abs e
      nlinarith [sq_abs z]
  exact_mod_cast this

namespace IsSgn
variable {A : Matrix V V ℝ} (h : IsSgn A)
include h

theorem tr : Aᵀ = -A := by ext i j; exact h.skew i j

theorem abs_le1 (i j : V) : |A i j| ≤ 1 := by
  by_cases e : i = j
  · subst e; simp [h.diag]
  · have := h.sq i j e
    rw [abs_le]; constructor <;> nlinarith

theorem isInt (i j : V) : ∃ z : ℤ, A i j = z := by
  by_cases e : i = j
  · subst e; exact ⟨0, by simp [h.diag]⟩
  · have : (A i j - 1) * (A i j + 1) = 0 := by linear_combination h.sq i j e
    rcases mul_eq_zero.mp this with g | g
    · exact ⟨1, by push_cast; linarith⟩
    · exact ⟨-1, by push_cast; linarith⟩

theorem M_eq (i j : V) : mM A i j = ∑ k, A i k * A j k := by
  simp only [mM, Matrix.neg_apply, Matrix.mul_apply, ← sum_neg_distrib]
  apply sum_congr rfl; intro k _; rw [h.skew j k]; ring

theorem M_symm (i j : V) : mM A j i = mM A i j := by
  rw [h.M_eq, h.M_eq]; exact sum_congr rfl fun _ _ => mul_comm _ _

theorem M_diag (i : V) : mM A i i = oo V - 1 := by
  rw [h.M_eq]
  have : ∀ k, A i k * A i k = 1 - if i = k then 1 else 0 := by
    intro k
    by_cases e : i = k
    · subst e; simp [h.diag]
    · simp [h.sq i k e, e]
  simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul,
    mul_one, oo]

theorem M_abs (i j : V) : |mM A i j| ≤ oo V - 1 := by
  rw [h.M_eq, ← h.M_diag i, h.M_eq]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  by_cases e : i = k
  · subst e; simp [h.diag]
  · rw [h.sq i k e]
    nlinarith [h.abs_le1 i k, h.abs_le1 j k, abs_nonneg (A i k), abs_nonneg (A j k)]

theorem dE_diag (i : V) : dE A i i = 0 := by simp [dE, h.M_diag]
theorem dE_symm (i j : V) : dE A j i = dE A i j := by
  simp only [dE, h.M_symm i j, eq_comm]
theorem M_off {i j : V} (e : i ≠ j) : mM A i j = -1 + dE A i j := by simp [dE, e]

theorem dE_abs (i j : V) : |dE A i j| ≤ oo V := by
  by_cases e : i = j
  · subst e; rw [h.dE_diag]; simpa using oo_nonneg
  · have := h.M_abs i j
    have q : dE A i j = mM A i j + 1 := by simp [dE, e]
    rw [q]; rw [abs_le] at *; constructor <;> linarith

theorem rs_int (i : V) : ∃ z : ℤ, rs A i = z := by
  choose z hz using h.isInt i
  exact ⟨∑ j, z j, by simp [rs, hz]⟩

theorem dE_int (i j : V) : ∃ z : ℤ, dE A i j = z := by
  choose z hz using h.isInt
  refine ⟨∑ k, z i k * z j k - (if i = j then (Fintype.card V : ℤ) else 0) + 1, ?_⟩
  simp only [dE, h.M_eq, hz, oo]
  push_cast; rfl

theorem rs_abs_le_sq (i : V) : |rs A i| ≤ rs A i ^ 2 := abs_le_sq_of_int (h.rs_int i)
theorem dE_abs_le_sq (i j : V) : |dE A i j| ≤ dE A i j ^ 2 := abs_le_sq_of_int (h.dE_int i j)

theorem rs_abs (i : V) : |rs A i| ≤ oo V := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun j _ => h.abs_le1 i j).trans ?_
  simp [oo]

theorem sig_le : sig A ≤ oo V ^ 3 := by
  have : ∀ i, rs A i ^ 2 ≤ oo V ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.rs_abs i) 2
  refine (sum_le_sum fun i _ => this i).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]; rw [← oo]; apply le_of_eq; ring

theorem ee_le : ee A ≤ oo V ^ 4 := by
  have : ∀ i j, dE A i j ^ 2 ≤ oo V ^ 2 := fun i j => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.dE_abs i j) 2
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => this i j).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]; rw [← oo]; apply le_of_eq; ring

theorem sig_int : ∃ z : ℕ, sig A = z := by
  choose z hz using h.rs_int
  refine ⟨∑ i, (z i).natAbs ^ 2, ?_⟩
  simp [sig, hz, Nat.cast_natAbs]

/-- The column sums. -/
theorem col (j : V) : ∑ i, A i j = -rs A j := by
  rw [rs, ← sum_neg_distrib]; exact sum_congr rfl (fun i _ => h.skew j i)

theorem sum_rs : ∑ i, rs A i = 0 := by
  have : ∑ i, rs A i = -∑ i, rs A i := by
    have e : ∑ i, rs A i = ∑ j, ∑ i, A i j := Finset.sum_comm
    exact e.trans (by simp only [h.col, sum_neg_distrib])
  linarith

theorem sum_M : ∑ i, ∑ j, mM A i j = sig A := by
  simp only [h.M_eq, sig]
  have : ∀ i, ∑ j, ∑ k, A i k * A j k = ∑ k, A i k * (-rs A k) := by
    intro i; rw [sum_comm]
    exact sum_congr rfl fun k _ => by rw [← mul_sum, h.col]
  simp only [this]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by rw [← sum_mul, h.col]; ring

theorem sum_dE : ∑ i, ∑ j, dE A i j = sig A := by
  simp only [dE, sum_add_distrib, sum_sub_distrib, h.sum_M, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul]
  simp only [oo]; ring

end IsSgn
end SavchenkoEight
