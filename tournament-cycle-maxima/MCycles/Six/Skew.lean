module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The sign matrix of an arbitrary tournament

`A` is skew with entries `± 1` off the diagonal. `s = A 1` is the vector of row sums, `t = A s`,
`M = - A ^ 2 = A Aᵀ` and `N = A M`. This file evaluates all sums over pairs of vertices that occur
in the count of 6-cycles. No regularity is assumed.
-/

namespace SixGap
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- Sign matrices of tournaments. -/
structure IsSkew (A : Matrix V V ℚ) : Prop where
  diag : ∀ i, A i i = 0
  skew : ∀ i j, A j i = -A i j
  sq : ∀ i j, i ≠ j → A i j * A i j = 1

/-- The order as a rational number. -/
def ord (V : Type*) [Fintype V] : ℚ := (Fintype.card V : ℚ)

def mM (A : Matrix V V ℚ) : Matrix V V ℚ := -(A * A)
def mN (A : Matrix V V ℚ) : Matrix V V ℚ := A * mM A
/-- Row sums: out-degree minus in-degree. -/
def rs (A : Matrix V V ℚ) (i : V) : ℚ := ∑ j, A i j
/-- The vector `A s`. -/
def rt (A : Matrix V V ℚ) (i : V) : ℚ := ∑ j, A i j * rs A j

def sg (A : Matrix V V ℚ) : ℚ := ∑ i, rs A i ^ 2
def tau (A : Matrix V V ℚ) : ℚ := ∑ i, rt A i ^ 2
def quart (A : Matrix V V ℚ) : ℚ := ∑ i, rs A i ^ 4
def mix (A : Matrix V V ℚ) : ℚ := ∑ i, rs A i ^ 2 * rt A i
/-- `tr M²`. -/
def S4 (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, mM A a b ^ 2
/-- `tr M³`. -/
def S6 (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, mN A a b ^ 2

namespace IsSkew
variable {A : Matrix V V ℚ} (h : IsSkew A)
include h

theorem tr : Aᵀ = -A := by ext i j; exact h.skew i j

theorem M_eq (i j : V) : mM A i j = ∑ k, A i k * A j k := by
  simp only [mM, Matrix.neg_apply, Matrix.mul_apply, ← sum_neg_distrib]
  apply sum_congr rfl; intro k _; rw [h.skew j k]; ring

theorem M_tr : (mM A)ᵀ = mM A := by simp [mM, h.tr]
theorem N_tr : (mN A)ᵀ = -mN A := by
  simp only [mN, transpose_mul, h.M_tr, h.tr]; simp [mM, Matrix.mul_assoc]
theorem M_symm (i j : V) : mM A j i = mM A i j := congrFun (congrFun h.M_tr i) j
theorem N_skew (i j : V) : mN A j i = -mN A i j := congrFun (congrFun h.N_tr i) j
theorem N_diag (i : V) : mN A i i = 0 := by have := h.N_skew i i; linarith

theorem sq_ite (i k : V) : A i k * A i k = 1 - if i = k then 1 else 0 := by
  by_cases e : i = k
  · subst e; simp [h.diag]
  · simp [h.sq i k e, e]

theorem M_diag (i : V) : mM A i i = ord V - 1 := by
  rw [h.M_eq]
  simp only [h.sq_ite, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul, mul_one, ord]

omit h in
theorem sum_one : ∑ _k : V, (1 : ℚ) = ord V := by simp [ord]
omit h in
theorem sum_c (c : ℚ) : ∑ _k : V, c = ord V * c := by simp [ord]

theorem col (j : V) : ∑ i, A i j = -rs A j := by
  rw [rs, ← sum_neg_distrib]; exact sum_congr rfl (fun i _ => h.skew j i)

/-- Quadratic forms of a skew matrix vanish. -/
theorem quad_zero (v : V → ℚ) : ∑ i, v i * ∑ j, A i j * v j = 0 := by
  have e : ∑ i, v i * ∑ j, A i j * v j = -∑ i, v i * ∑ j, A i j * v j := by
    conv_lhs => simp only [mul_sum]; rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [h.skew i j]; ring
  linarith

/-- Moving a skew matrix to the other side. -/
theorem adj (u v : V → ℚ) : ∑ i, u i * ∑ j, A i j * v j = -∑ j, v j * ∑ i, A j i * u i := by
  simp only [mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [h.skew i j]; ring

/-! ### Single sums -/

theorem sum_s : ∑ i, rs A i = 0 := by
  have := h.quad_zero (fun _ => 1)
  simpa [rs] using this
theorem sum_t : ∑ i, rt A i = -sg A := by
  have := h.adj (fun _ => 1) (rs A)
  simp only [one_mul, mul_one] at this
  rw [sg, show ∑ i, rt A i = ∑ i, ∑ j, A i j * rs A j from rfl, this]
  congr 1; exact sum_congr rfl fun i _ => by rw [pow_two]; rfl
theorem sum_st : ∑ i, rs A i * rt A i = 0 := h.quad_zero (rs A)
theorem sum_sAt : ∑ i, rs A i * ∑ j, A i j * rt A j = -tau A := by
  rw [h.adj, tau]; congr 1; exact sum_congr rfl fun i _ => by rw [pow_two]; rfl

omit h in
theorem mul_mul_sum (B C : Matrix V V ℚ) (v : V → ℚ) (i : V) :
    ∑ j, (B * C) i j * v j = ∑ j, B i j * ∑ k, C j k * v k := by
  simp only [Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

omit h in
theorem M_vec (v : V → ℚ) (i : V) : ∑ j, mM A i j * v j = -∑ j, A i j * ∑ k, A j k * v k := by
  rw [← mul_mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by simp [mM]

theorem M_row (i : V) : ∑ j, mM A i j = -rt A i := by
  have := M_vec (A := A) (fun _ => 1) i
  simpa [rt, rs] using this
theorem N_row (i : V) : ∑ j, mN A i j = -∑ j, A i j * rt A j := by
  have := mul_mul_sum A (mM A) (fun _ => 1) i
  simp only [mul_one, h.M_row] at this
  rw [mN, this, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring
theorem AM_row (i : V) : ∑ j, A i j * mM A i j = 0 := by
  rw [← h.N_diag i, mN, Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [h.M_symm i j]

/-! ### Double sums -/

omit h in
theorem prod_sum (u v : V → ℚ) : ∑ a, ∑ b, u a * v b = (∑ a, u a) * ∑ b, v b := by
  rw [sum_mul]; exact sum_congr rfl fun a _ => by rw [mul_sum]
omit h in
theorem swap_symm (F : V → V → ℚ) (hF : ∀ a b, F b a = F a b) (u : V → ℚ) :
    ∑ a, ∑ b, F a b * u b = ∑ a, ∑ b, F a b * u a := by
  rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hF]
omit h in
theorem swap_skew (F : V → V → ℚ) (hF : ∀ a b, F b a = -F a b) (u : V → ℚ) :
    ∑ a, ∑ b, F a b * u b = -∑ a, ∑ b, F a b * u a := by
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun b _ => by rw [hF]; ring

theorem D_M : ∑ a, ∑ b, mM A a b = sg A := by
  simp only [h.M_row, sum_neg_distrib, h.sum_t, neg_neg]
theorem D_Mt : ∑ a, ∑ b, mM A a b * (rt A a + rt A b) = -(2 * tau A) := by
  simp only [mul_add, sum_add_distrib]
  rw [swap_symm _ h.M_symm]
  simp only [← sum_mul, h.M_row, tau]
  rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun a _ => by ring
theorem D_Mss : ∑ a, ∑ b, mM A a b * (rs A a * rs A b) = tau A := by
  have e : ∀ a, ∑ b, mM A a b * (rs A a * rs A b) = -(rs A a * ∑ j, A a j * rt A j) := by
    intro a
    have := M_vec (A := A) (rs A) a
    rw [show ∑ j, A a j * rt A j = ∑ j, A a j * ∑ k, A j k * rs A k from rfl, ← mul_neg, ← this,
      mul_sum]
    exact sum_congr rfl fun b _ => by ring
  simp only [e, sum_neg_distrib, h.sum_sAt, neg_neg]
theorem D_tt : ∑ a, ∑ b, (rt A a + rt A b) ^ 2 = 2 * ord V * tau A + 2 * sg A ^ 2 := by
  have e : ∀ a b, (rt A a + rt A b) ^ 2 = rt A a ^ 2 * 1 + 1 * rt A b ^ 2 + 2 * (rt A a * rt A b) :=
    fun a b => by ring
  simp only [e, sum_add_distrib, ← mul_sum (a := (2 : ℚ)), prod_sum, h.sum_t, sum_one]
  simp only [tau]; ring
theorem D_ssss : ∑ a, ∑ b, (rs A a * rs A b) ^ 2 = sg A ^ 2 := by
  simp only [mul_pow, prod_sum]; simp only [sg]; ring
theorem D_tss : ∑ a, ∑ b, (rt A a + rt A b) * (rs A a * rs A b) = 0 := by
  have e : ∀ a b, (rt A a + rt A b) * (rs A a * rs A b) =
      (rs A a * rt A a) * rs A b + rs A a * (rs A b * rt A b) := fun a b => by ring
  simp only [e, sum_add_distrib, prod_sum, h.sum_st, h.sum_s]; ring
theorem D_t : ∑ a, ∑ b, (rt A a + rt A b) = -(2 * ord V * sg A) := by
  have e : ∀ a b, rt A a + rt A b = rt A a * 1 + 1 * rt A b := fun a b => by ring
  simp only [e, sum_add_distrib, prod_sum, h.sum_t, sum_one]; ring
theorem D_ss : ∑ a, ∑ b, rs A a * rs A b = 0 := by rw [prod_sum, h.sum_s]; ring
theorem D_AA : ∑ a, ∑ b, A a b ^ 2 = ord V * (ord V - 1) := by
  have e : ∀ i, ∑ j, A i j ^ 2 = ord V - 1 := by
    intro i; rw [← h.M_diag i, h.M_eq]; exact sum_congr rfl fun j _ => by ring
  simp only [e, sum_c]
theorem D_dd : ∑ a, ∑ b, (rs A a - rs A b) ^ 2 = 2 * ord V * sg A := by
  have e : ∀ a b, (rs A a - rs A b) ^ 2 = rs A a ^ 2 * 1 + 1 * rs A b ^ 2 - 2 * (rs A a * rs A b) :=
    fun a b => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum (a := (2 : ℚ)), prod_sum, h.sum_s, sum_one]
  simp only [sg]; ring
theorem D_AN : ∑ a, ∑ b, mN A a b * A a b = S4 A := by
  have e : ∀ a, ∑ b, mN A a b * A a b = ∑ b, mM A a b * mM A a b := by
    intro a
    have e1 : ∑ b, mN A a b * A a b = -(mN A * A) a a := by
      rw [Matrix.mul_apply, ← sum_neg_distrib]
      exact sum_congr rfl fun b _ => by rw [h.skew a b]; ring
    have e2 : mN A * A = -(mM A * mM A) := by simp [mN, mM, Matrix.mul_assoc]
    rw [e1, e2, Matrix.neg_apply, neg_neg, Matrix.mul_apply]
    exact sum_congr rfl fun b _ => by rw [h.M_symm a b]
  simp only [e, S4, pow_two]
theorem D_Nd : ∑ a, ∑ b, mN A a b * (rs A a - rs A b) = 2 * tau A := by
  simp only [mul_sub, sum_sub_distrib]
  rw [swap_skew _ h.N_skew]
  have e : ∑ a, ∑ b, mN A a b * rs A a = tau A := by
    simp only [← sum_mul, h.N_row]
    have := h.sum_sAt
    have : ∑ i, -(∑ j, A i j * rt A j) * rs A i = -∑ i, rs A i * ∑ j, A i j * rt A j := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [this, h.sum_sAt, neg_neg]
  rw [e]; ring
theorem D_Ad : ∑ a, ∑ b, A a b * (rs A a - rs A b) = 2 * sg A := by
  simp only [mul_sub, sum_sub_distrib]
  rw [swap_skew _ h.skew]
  have e : ∑ a, ∑ b, A a b * rs A a = sg A := by
    simp only [← sum_mul, sg, pow_two]; rfl
  rw [e]; ring
theorem D_AMd : ∑ a, ∑ b, A a b * mM A a b * (rs A a - rs A b) = 0 := by
  simp only [mul_sub, sum_sub_distrib]
  rw [swap_skew (fun a b => A a b * mM A a b) fun a b => by rw [h.skew a b, h.M_symm a b]; ring]
  simp only [← sum_mul, h.AM_row]; simp
theorem D_AAM : ∑ a, ∑ b, A a b ^ 2 * mM A a b = sg A - ord V * (ord V - 1) := by
  have e : ∀ a b, A a b ^ 2 * mM A a b = mM A a b - if a = b then ord V - 1 else 0 := by
    intro a b
    rw [pow_two, h.sq_ite]
    by_cases g : a = b
    · subst g; simp [h.M_diag]
    · simp [g]
  simp only [e, sum_sub_distrib, h.D_M, sum_ite_eq, mem_univ, ite_true, sum_c]; ring

end IsSkew
end SixGap
