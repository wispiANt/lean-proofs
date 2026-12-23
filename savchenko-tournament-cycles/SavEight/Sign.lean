module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The sign matrix of a regular tournament

`A` is skew with entries `± 1` off the diagonal and zero row sums. `M = - A ^ 2 = A * Aᵀ`,
`N = A * M`, `L = M * M`. All cycle counts below are expressed through sums of products of their
entries.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- Sign matrices of regular tournaments. -/
structure IsSign (A : Matrix V V ℚ) : Prop where
  diag : ∀ i, A i i = 0
  skew : ∀ i j, A j i = -A i j
  sq : ∀ i j, i ≠ j → A i j * A i j = 1
  row : ∀ i, ∑ j, A i j = 0

/-- The order as a rational number. -/
def ord (V : Type*) [Fintype V] : ℚ := (Fintype.card V : ℚ)

def mM (A : Matrix V V ℚ) : Matrix V V ℚ := -(A * A)
def mN (A : Matrix V V ℚ) : Matrix V V ℚ := A * mM A
def mL (A : Matrix V V ℚ) : Matrix V V ℚ := mM A * mM A
/-- The all-ones matrix. -/
def mJ : Matrix V V ℚ := fun _ _ => 1

def S4 (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, mM A a b ^ 2
def S6 (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, mM A a b * mL A a b
def S8 (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, mL A a b ^ 2
def K3 (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, mM A a b ^ 3
def K4 (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, mM A a b ^ 4
def Y (A : Matrix V V ℚ) : ℚ := ∑ a, mL A a a ^ 2
def Th (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, A a b * mM A a b * mN A a b
def X (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, A a b * mM A a b ^ 2 * mN A a b

theorem trace_mul_sum (C D : Matrix V V ℚ) : (C * D).trace = ∑ a, ∑ b, C a b * D b a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

theorem sum_mul_symm (C D : Matrix V V ℚ) (hD : ∀ i j, D j i = D i j) :
    ∑ a, ∑ b, C a b * D a b = (C * D).trace := by
  rw [trace_mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hD a b]

theorem sum_mul_skew (C D : Matrix V V ℚ) (hD : ∀ i j, D j i = -D i j) :
    ∑ a, ∑ b, C a b * D a b = -(C * D).trace := by
  rw [trace_mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun b _ => by rw [hD a b]; ring

namespace IsSign
variable {A : Matrix V V ℚ} (h : IsSign A)
include h

theorem tr : Aᵀ = -A := by ext i j; exact h.skew i j

theorem M_eq (i j : V) : mM A i j = ∑ k, A i k * A j k := by
  simp only [mM, Matrix.neg_apply, Matrix.mul_apply, ← sum_neg_distrib]
  apply sum_congr rfl; intro k _; rw [h.skew j k]; ring

theorem M_tr : (mM A)ᵀ = mM A := by simp [mM, h.tr]
theorem N_tr : (mN A)ᵀ = -mN A := by
  simp only [mN, transpose_mul, h.M_tr, h.tr]; simp [mM, Matrix.mul_assoc]
theorem L_tr : (mL A)ᵀ = mL A := by simp [mL, h.M_tr]
theorem O_tr : (A * mL A)ᵀ = -(A * mL A) := by
  simp only [transpose_mul, h.L_tr, h.tr]; simp [mL, mM, Matrix.mul_assoc]

theorem M_symm (i j : V) : mM A j i = mM A i j := congrFun (congrFun h.M_tr i) j
theorem N_skew (i j : V) : mN A j i = -mN A i j := congrFun (congrFun h.N_tr i) j
theorem L_symm (i j : V) : mL A j i = mL A i j := congrFun (congrFun h.L_tr i) j
theorem N_diag (i : V) : mN A i i = 0 := by have := h.N_skew i i; linarith
theorem O_diag (i : V) : (A * mL A) i i = 0 := by
  have : (A * mL A) i i = -(A * mL A) i i := congrFun (congrFun h.O_tr i) i
  linarith

theorem M_diag (i : V) : mM A i i = ord V - 1 := by
  rw [h.M_eq]
  have : ∀ k, A i k * A i k = 1 - if i = k then 1 else 0 := by
    intro k
    by_cases e : i = k
    · subst e; simp [h.diag]
    · simp [h.sq i k e, e]
  simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul,
    mul_one, ord]

theorem AJ : A * mJ = 0 := by ext i j; simpa [Matrix.mul_apply, mJ] using h.row i
theorem col (j : V) : ∑ i, A i j = 0 := by
  have : ∑ i, A i j = -∑ i, A j i := by
    rw [← sum_neg_distrib]; exact sum_congr rfl (fun i _ => h.skew j i)
  rw [this, h.row]; simp
theorem JA : mJ * A = 0 := by ext i j; simpa [Matrix.mul_apply, mJ] using h.col j
theorem MJ : mM A * mJ = 0 := by simp [mM, Matrix.mul_assoc, h.AJ]
theorem JM : mJ * mM A = 0 := by simp [mM, ← Matrix.mul_assoc, h.JA]

theorem M_row (i : V) : ∑ j, mM A i j = 0 := by
  have := congrFun (congrFun h.MJ i) i
  simpa [Matrix.mul_apply, mJ] using this
theorem M_col (j : V) : ∑ i, mM A i j = 0 := by
  have := congrFun (congrFun h.JM j) j
  simpa [Matrix.mul_apply, mJ] using this
theorem L_row (i : V) : ∑ j, mL A i j = 0 := by
  have : mL A * mJ = 0 := by rw [mL, Matrix.mul_assoc, h.MJ, Matrix.mul_zero]
  have := congrFun (congrFun this i) i
  simpa [Matrix.mul_apply, mJ] using this

/-! ### Basic sums -/

theorem sum_M : ∑ a, ∑ b, mM A a b = 0 := by simp [h.M_row]
theorem sum_L : ∑ a, ∑ b, mL A a b = 0 := by simp [h.L_row]
theorem sum_L_diag : ∑ a, mL A a a = S4 A := by
  simp only [mL, Matrix.mul_apply, S4]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [h.M_symm a b]; ring
theorem trace_L : (mL A).trace = S4 A := h.sum_L_diag
theorem trace_ML : (mM A * mL A).trace = S6 A := (sum_mul_symm _ _ h.L_symm).symm
theorem trace_LL : (mL A * mL A).trace = S8 A := by
  rw [← sum_mul_symm _ _ h.L_symm]; simp only [S8, pow_two]
theorem sum_AN : ∑ a, ∑ b, A a b * mN A a b = S4 A := by
  rw [sum_mul_skew _ _ h.N_skew, ← h.trace_L, ← trace_neg]
  congr 1; simp [mN, mL, mM, Matrix.mul_assoc]
theorem sum_NN : ∑ a, ∑ b, mN A a b ^ 2 = S6 A := by
  simp only [pow_two]
  rw [sum_mul_skew _ _ h.N_skew, ← h.trace_ML, ← trace_neg]
  congr 1; simp [mN, mL, mM, Matrix.mul_assoc]

omit h in
/-- Evaluation of a double sum from the symmetrised summand. -/
theorem pair_sum (h : IsSign A) (F : V → V → ℚ) (k0 k1 k2 k3 k4 l1 l2 l3 u1 u2 u3 u4 d0 d1 d2 : ℚ)
    (hF : ∀ a b, F a b + F b a = k0 + k1 * mM A a b + k2 * mM A a b ^ 2 + k3 * mM A a b ^ 3
      + k4 * mM A a b ^ 4 + l1 * mL A a b + l2 * (mM A a b * mL A a b) + l3 * mL A a b ^ 2
      + u1 * mN A a b ^ 2 + u2 * (A a b * mN A a b) + u3 * (A a b * mM A a b * mN A a b)
      + u4 * (A a b * mM A a b ^ 2 * mN A a b)
      + if a = b then d0 + d1 * mL A a a + d2 * mL A a a ^ 2 else 0) :
    2 * ∑ a, ∑ b, F a b = k0 * ord V ^ 2 + k2 * S4 A + k3 * K3 A + k4 * K4 A + l2 * S6 A
      + l3 * S8 A + u1 * S6 A + u2 * S4 A + u3 * Th A + u4 * X A
      + (d0 * ord V + d1 * S4 A + d2 * Y A) := by
  have e : 2 * ∑ a, ∑ b, F a b = ∑ a, ∑ b, (F a b + F b a) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun a b => F b a)]; ring
  rw [e]
  simp only [hF, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, h.sum_M, h.sum_L,
    h.sum_AN, h.sum_NN, h.sum_L_diag]
  simp only [sum_const, card_univ, nsmul_eq_mul, S4, S6, S8, K3, K4, Th, X, Y, ord]
  ring

end IsSign
end SavchenkoEight
