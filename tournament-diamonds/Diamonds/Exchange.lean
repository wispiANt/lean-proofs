module

public import Diamonds.Reversal
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Exchanging three vertices of a skew conference matrix for four new ones

`Z` is the set of remaining vertices, `A` the sign matrix on `Z`, and `x₁, x₂, x₃` are the columns of
the three removed vertices. `f = x₁ x₂ x₃` and `g = A f`. The file computes `tr S⁴` for the matrix
`S` of order `N + 1` described in section 3 of `informal-proof.md`.
-/

namespace TournamentDiamonds
open Finset Matrix

/-- What is used about the skew conference matrix of order `N`, after the removal of three
vertices with mutual signs `-1, 1, 1`. -/
structure Removed {Z : Type*} [Fintype Z] [DecidableEq Z] (A : Matrix Z Z ℚ) (x₁ x₂ x₃ : Z → ℚ)
    (N : ℚ) : Prop where
  skew : ∀ i j, A j i = - A i j
  sq₁ : ∀ i, x₁ i ^ 2 = 1
  sq₂ : ∀ i, x₂ i ^ 2 = 1
  sq₃ : ∀ i, x₃ i ^ 2 = 1
  card : (Fintype.card Z : ℚ) = N - 3
  AA : ∀ i j, ∑ k, A i k * A k j =
    x₁ i * x₁ j + x₂ i * x₂ j + x₃ i * x₃ j - if i = j then N - 1 else 0
  Ax₁ : ∀ i, ∑ k, A i k * x₁ k = - x₂ i + x₃ i
  Ax₂ : ∀ i, ∑ k, A i k * x₂ k = x₁ i + x₃ i
  Ax₃ : ∀ i, ∑ k, A i k * x₃ k = - x₁ i - x₂ i
  x₁₂ : ∑ k, x₁ k * x₂ k = -1
  x₁₃ : ∑ k, x₁ k * x₃ k = -1
  x₂₃ : ∑ k, x₂ k * x₃ k = 1

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {A : Matrix Z Z ℚ} {x₁ x₂ x₃ : Z → ℚ} {N : ℚ}

/-- The product of the three columns. -/
def fv (x₁ x₂ x₃ : Z → ℚ) (i : Z) : ℚ := x₁ i * x₂ i * x₃ i

/-- `g = A f`. -/
def gv (A : Matrix Z Z ℚ) (x₁ x₂ x₃ : Z → ℚ) (i : Z) : ℚ := ∑ k, A i k * fv x₁ x₂ x₃ k

/-- The columns of the four new vertices. -/
def bv (x₁ x₂ x₃ : Z → ℚ) (i : Z) : Fin 4 → ℚ :=
  ![(fv x₁ x₂ x₃ i - x₁ i + x₂ i + x₃ i) / 2, (fv x₁ x₂ x₃ i + x₁ i - x₂ i + x₃ i) / 2,
    (fv x₁ x₂ x₃ i + x₁ i + x₂ i - x₃ i) / 2, (x₁ i + x₂ i + x₃ i - fv x₁ x₂ x₃ i) / 2]

omit [Fintype Z] [DecidableEq Z] in
theorem bv0 (i : Z) : bv x₁ x₂ x₃ i 0 = (1 / 2) * (1 * fv x₁ x₂ x₃ i + (-1) * x₁ i + 1 * x₂ i +
    1 * x₃ i) := by simp [bv]; ring

omit [Fintype Z] [DecidableEq Z] in
theorem bv1 (i : Z) : bv x₁ x₂ x₃ i 1 = (1 / 2) * (1 * fv x₁ x₂ x₃ i + 1 * x₁ i + (-1) * x₂ i +
    1 * x₃ i) := by simp [bv]; ring

omit [Fintype Z] [DecidableEq Z] in
theorem bv2 (i : Z) : bv x₁ x₂ x₃ i 2 = (1 / 2) * (1 * fv x₁ x₂ x₃ i + 1 * x₁ i + 1 * x₂ i +
    (-1) * x₃ i) := by simp [bv]; ring

omit [Fintype Z] [DecidableEq Z] in
theorem bv3 (i : Z) : bv x₁ x₂ x₃ i 3 = (1 / 2) * ((-1) * fv x₁ x₂ x₃ i + 1 * x₁ i + 1 * x₂ i +
    1 * x₃ i) := by simp [bv]; ring

/-- The arcs between the four new vertices. -/
def Kmat : Matrix (Fin 4) (Fin 4) ℚ := !![0, -1, -1, 1; 1, 0, -1, -1; 1, 1, 0, 1; -1, 1, -1, 0]

/-- The matrix `S₀` of order `N + 1`. -/
def S0 (A : Matrix Z Z ℚ) (x₁ x₂ x₃ : Z → ℚ) : Matrix (Z ⊕ Fin 4) (Z ⊕ Fin 4) ℚ :=
  fromBlocks A (of (bv x₁ x₂ x₃)) (-(of (bv x₁ x₂ x₃))ᵀ) Kmat

namespace Removed
variable (h : Removed A x₁ x₂ x₃ N)
include h

/-! ### Sums over `Z` -/

theorem f_sq (i : Z) : fv x₁ x₂ x₃ i ^ 2 = 1 := by
  simp only [fv, mul_pow, h.sq₁, h.sq₂, h.sq₃, mul_one]

theorem sum_one (y : Z → ℚ) (hy : ∀ i, y i ^ 2 = 1) : ∑ i, y i ^ 2 = N - 3 := by
  simp [hy, ← h.card]

theorem x₁f : ∑ k, x₁ k * fv x₁ x₂ x₃ k = 1 := by
  rw [← h.x₂₃]; exact sum_congr rfl fun i _ => by
    simp only [fv]; linear_combination (x₂ i * x₃ i) * h.sq₁ i

theorem x₂f : ∑ k, x₂ k * fv x₁ x₂ x₃ k = -1 := by
  rw [← h.x₁₃]; exact sum_congr rfl fun i _ => by
    simp only [fv]; linear_combination (x₁ i * x₃ i) * h.sq₂ i

theorem x₃f : ∑ k, x₃ k * fv x₁ x₂ x₃ k = -1 := by
  rw [← h.x₁₂]; exact sum_congr rfl fun i _ => by
    simp only [fv]; linear_combination (x₁ i * x₂ i) * h.sq₃ i

/-- Moving the skew matrix `A` across a sum. -/
theorem move (y z : Z → ℚ) :
    ∑ i, (∑ k, A i k * y k) * z i = - ∑ k, y k * ∑ i, A k i * z i := by
  simp only [sum_mul, mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [h.skew k i]; ring

theorem gx₁ : ∑ i, gv A x₁ x₂ x₃ i * x₁ i = 0 := by
  have e : ∀ k, fv x₁ x₂ x₃ k * (- x₂ k + x₃ k) =
    - (x₂ k * fv x₁ x₂ x₃ k) + x₃ k * fv x₁ x₂ x₃ k := fun k => by ring
  simp only [gv, h.move, h.Ax₁, e, sum_add_distrib, sum_neg_distrib, h.x₂f, h.x₃f]; norm_num

theorem gx₂ : ∑ i, gv A x₁ x₂ x₃ i * x₂ i = 0 := by
  have e : ∀ k, fv x₁ x₂ x₃ k * (x₁ k + x₃ k) =
    x₁ k * fv x₁ x₂ x₃ k + x₃ k * fv x₁ x₂ x₃ k := fun k => by ring
  simp only [gv, h.move, h.Ax₂, e, sum_add_distrib, h.x₁f, h.x₃f]; norm_num

theorem gx₃ : ∑ i, gv A x₁ x₂ x₃ i * x₃ i = 0 := by
  have e : ∀ k, fv x₁ x₂ x₃ k * (- x₁ k - x₂ k) =
    - (x₁ k * fv x₁ x₂ x₃ k) - x₂ k * fv x₁ x₂ x₃ k := fun k => by ring
  simp only [gv, h.move, h.Ax₃, e, sum_sub_distrib, sum_neg_distrib, h.x₁f, h.x₂f]; norm_num

theorem gf : ∑ i, gv A x₁ x₂ x₃ i * fv x₁ x₂ x₃ i = 0 := by
  have := h.move (fv x₁ x₂ x₃) (fv x₁ x₂ x₃)
  have e : ∑ k, fv x₁ x₂ x₃ k * ∑ i, A k i * fv x₁ x₂ x₃ i =
      ∑ i, (∑ k, A i k * fv x₁ x₂ x₃ k) * fv x₁ x₂ x₃ i := sum_congr rfl fun k _ => mul_comm _ _
  rw [e] at this
  simp only [gv]; linarith

/-- `A g = A² f`. -/
theorem Ag (i : Z) : ∑ k, A i k * gv A x₁ x₂ x₃ k =
    x₁ i - x₂ i - x₃ i - (N - 1) * fv x₁ x₂ x₃ i := by
  have e : ∑ k, A i k * gv A x₁ x₂ x₃ k =
      ∑ j, (∑ k, A i k * A k j) * fv x₁ x₂ x₃ j := by
    simp only [gv, mul_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have e2 : ∀ j, (∑ k, A i k * A k j) * fv x₁ x₂ x₃ j =
      x₁ i * (x₁ j * fv x₁ x₂ x₃ j) + x₂ i * (x₂ j * fv x₁ x₂ x₃ j) +
      x₃ i * (x₃ j * fv x₁ x₂ x₃ j) - if i = j then (N - 1) * fv x₁ x₂ x₃ j else 0 := by
    intro j; rw [h.AA]; split_ifs <;> ring
  rw [e]
  simp only [e2, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.x₁f, h.x₂f, h.x₃f, sum_ite_eq,
    mem_univ, if_true]
  ring

theorem gg : ∑ i, gv A x₁ x₂ x₃ i ^ 2 = (N - 1) * (N - 3) - 3 := by
  have e : ∑ i, gv A x₁ x₂ x₃ i ^ 2 =
      ∑ i, (∑ k, A i k * fv x₁ x₂ x₃ k) * gv A x₁ x₂ x₃ i :=
    sum_congr rfl fun i _ => by simp only [gv]; ring
  have e2 : ∀ k, fv x₁ x₂ x₃ k * (x₁ k - x₂ k - x₃ k - (N - 1) * fv x₁ x₂ x₃ k) =
      x₁ k * fv x₁ x₂ x₃ k - x₂ k * fv x₁ x₂ x₃ k - x₃ k * fv x₁ x₂ x₃ k -
        (N - 1) * fv x₁ x₂ x₃ k ^ 2 := fun k => by ring
  rw [e, h.move]
  simp only [h.Ag, e2, sum_sub_distrib, ← mul_sum, h.x₁f, h.x₂f, h.x₃f, h.sum_one _ h.f_sq]
  ring

/-- The sum of the product of two linear combinations of `g, x₁, x₂, x₃, f`. -/
theorem sum_comb (a b c d e a' b' c' d' e' : ℚ) :
    ∑ i, (a * gv A x₁ x₂ x₃ i + b * x₁ i + c * x₂ i + d * x₃ i + e * fv x₁ x₂ x₃ i) *
      (a' * gv A x₁ x₂ x₃ i + b' * x₁ i + c' * x₂ i + d' * x₃ i + e' * fv x₁ x₂ x₃ i) =
    a * a' * ((N - 1) * (N - 3) - 3) + (b * b' + c * c' + d * d' + e * e') * (N - 3) -
      (b * c' + c * b') - (b * d' + d * b') + (c * d' + d * c') + (b * e' + e * b') -
      (c * e' + e * c') - (d * e' + e * d') := by
  have E : ∀ i, (a * gv A x₁ x₂ x₃ i + b * x₁ i + c * x₂ i + d * x₃ i + e * fv x₁ x₂ x₃ i) *
      (a' * gv A x₁ x₂ x₃ i + b' * x₁ i + c' * x₂ i + d' * x₃ i + e' * fv x₁ x₂ x₃ i) =
      (a * a') * gv A x₁ x₂ x₃ i ^ 2 + (b * b') * x₁ i ^ 2 + (c * c') * x₂ i ^ 2 +
      (d * d') * x₃ i ^ 2 + (e * e') * fv x₁ x₂ x₃ i ^ 2 +
      (a * b' + b * a') * (gv A x₁ x₂ x₃ i * x₁ i) + (a * c' + c * a') * (gv A x₁ x₂ x₃ i * x₂ i) +
      (a * d' + d * a') * (gv A x₁ x₂ x₃ i * x₃ i) +
      (a * e' + e * a') * (gv A x₁ x₂ x₃ i * fv x₁ x₂ x₃ i) +
      (b * c' + c * b') * (x₁ i * x₂ i) + (b * d' + d * b') * (x₁ i * x₃ i) +
      (c * d' + d * c') * (x₂ i * x₃ i) + (b * e' + e * b') * (x₁ i * fv x₁ x₂ x₃ i) +
      (c * e' + e * c') * (x₂ i * fv x₁ x₂ x₃ i) + (d * e' + e * d') * (x₃ i * fv x₁ x₂ x₃ i) :=
    fun i => by ring
  simp only [E, sum_add_distrib, ← mul_sum, h.gg, h.gx₁, h.gx₂, h.gx₃, h.gf, h.x₁₂, h.x₁₃, h.x₂₃,
    h.x₁f, h.x₂f, h.x₃f, h.sum_one _ h.f_sq, h.sum_one _ h.sq₁, h.sum_one _ h.sq₂,
    h.sum_one _ h.sq₃]
  ring

/-! ### The square of `S₀` -/

/-- Old against old. -/
theorem sq_old (i j : Z) : (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inl j) =
    -(if i = j then N - 1 else 0) - fv x₁ x₂ x₃ i * fv x₁ x₂ x₃ j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [S0, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, h.AA,
    Fin.sum_univ_four, Matrix.neg_apply, transpose_apply, of_apply, bv0, bv1, bv2, bv3]
  ring

/-- Old rows against new columns in the square of S₀. -/
theorem sq_new (i : Z) (l : Fin 4) : (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inr l) =
    ![1 / 2, 1 / 2, 1 / 2, -1 / 2] l * gv A x₁ x₂ x₃ i + ![1 / 2, 1 / 2, 1 / 2, -1 / 2] l * x₁ i +
    ![-1 / 2, -1 / 2, -1 / 2, 1 / 2] l * x₂ i + ![-1 / 2, -1 / 2, -1 / 2, 1 / 2] l * x₃ i +
    ![3 / 2, -1 / 2, -1 / 2, 1 / 2] l * fv x₁ x₂ x₃ i := by
  have key : ∀ p q r s : ℚ,
      ∑ k, A i k * ((1 / 2) * (p * fv x₁ x₂ x₃ k + q * x₁ k + r * x₂ k + s * x₃ k)) =
      (1 / 2) * (p * gv A x₁ x₂ x₃ i + q * (- x₂ i + x₃ i) + r * (x₁ i + x₃ i) +
        s * (- x₁ i - x₂ i)) := by
    intro p q r s
    rw [← h.Ax₁, ← h.Ax₂, ← h.Ax₃, gv]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [S0, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Fin.sum_univ_four,
    of_apply]
  fin_cases l
  · simp only [Fin.zero_eta, bv0, bv1, bv2, bv3, key]; simp [Kmat]; ring
  · simp only [Fin.mk_one, bv0, bv1, bv2, bv3, key]; simp [Kmat]; ring
  · simp only [Fin.reduceFinMk, bv0, bv1, bv2, bv3, key]; simp [Kmat]; ring
  · simp only [Fin.reduceFinMk, bv0, bv1, bv2, bv3, key]; simp [Kmat]; ring

/-- Sums of products of the new columns. -/
theorem sum_bb (a b c d a' b' c' d' : ℚ) :
    ∑ i, ((1 / 2) * (a * fv x₁ x₂ x₃ i + b * x₁ i + c * x₂ i + d * x₃ i)) *
      ((1 / 2) * (a' * fv x₁ x₂ x₃ i + b' * x₁ i + c' * x₂ i + d' * x₃ i)) =
    (1 / 4) * ((b * b' + c * c' + d * d' + a * a') * (N - 3) -
      (b * c' + c * b') - (b * d' + d * b') + (c * d' + d * c') + (b * a' + a * b') -
      (c * a' + a * c') - (d * a' + a * d')) := by
  have := h.sum_comb 0 (b / 2) (c / 2) (d / 2) (a / 2) 0 (b' / 2) (c' / 2) (d' / 2) (a' / 2)
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (this.trans ?_) <;> ring

/-- New against new. -/
theorem sq_new_new (l l' : Fin 4) : (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inr l) (.inr l') =
    !![-N, 1, 1, -1; 1, -N, -1, 1; 1, -1, -N, 1; -1, 1, 1, -N] l l' := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [S0, fromBlocks_apply₂₁, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.neg_apply,
    transpose_apply, of_apply, neg_mul, sum_neg_distrib]
  fin_cases l <;> fin_cases l' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, bv0, bv1, bv2, bv3, h.sum_bb,
      Fin.sum_univ_four] <;>
    simp [Kmat] <;> ring

theorem S0_skew (x y : Z ⊕ Fin 4) : S0 A x₁ x₂ x₃ y x = - S0 A x₁ x₂ x₃ x y := by
  have hK : ∀ l l' : Fin 4, Kmat l' l = - Kmat l l' := by
    intro l l'; fin_cases l <;> fin_cases l' <;> simp [Kmat]
  rcases x with i | l <;> rcases y with j | l'
  · exact h.skew i j
  · simp [S0]
  · simp [S0]
  · exact hK l l'

theorem sq_symm (x y : Z ⊕ Fin 4) : (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) y x =
    (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) x y := by
  simp only [Matrix.mul_apply]
  exact sum_congr rfl fun z _ => by rw [h.S0_skew z y, h.S0_skew x z]; ring

theorem trace_S0 : trace (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃ * (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃)) =
    N ^ 3 + 4 * N ^ 2 - 3 * N := by
  have e : trace (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃ * (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃)) =
      ∑ x, ∑ y, (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) x y * (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) x y := by
    simp only [trace, Matrix.diag_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun y _ => by rw [h.sq_symm x y]
  rw [e]
  simp only [Fintype.sum_sum_type, h.sq_symm (.inl _) (.inr _), sum_add_distrib]
  have t1 : ∑ i, ∑ j, (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inl j) *
      (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inl j) = (N - 3) * (N ^ 2 + N - 4) := by
    have r : ∀ i, ∑ j, (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inl j) *
        (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inl j) = N ^ 2 + N - 4 := by
      intro i
      have p : ∀ j, (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inl j) *
          (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inl j) =
          fv x₁ x₂ x₃ j ^ 2 + if i = j then N ^ 2 - 1 else 0 := by
        intro j
        rw [h.sq_old]
        have a := h.f_sq i
        split_ifs with q
        · subst q
          linear_combination (2 * (N - 1) + fv x₁ x₂ x₃ i ^ 2) * a
        · linear_combination (fv x₁ x₂ x₃ j ^ 2) * a
      simp only [p, sum_add_distrib, h.sum_one _ h.f_sq, sum_ite_eq, mem_univ, if_true]; ring
    simp only [r, sum_const, card_univ, nsmul_eq_mul, h.card]
  have t2 : ∑ i, ∑ l, (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inr l) *
      (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl i) (.inr l) = N ^ 2 + 2 * N - 12 := by
    rw [sum_comm]
    simp only [h.sq_new, h.sum_comb, Fin.sum_univ_four]
    simp; ring
  rw [t1, t2, sum_comm, t2]
  simp only [h.sq_new_new, Fin.sum_univ_four]
  simp; ring

theorem cube_S0 {v : Z} (v₁ : x₁ v = 1) (v₂ : x₂ v = 1) (v₃ : x₃ v = 1) :
    (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl v) (.inr 0) =
      1 - 3 / 2 * N + 3 / 2 * gv A x₁ x₂ x₃ v := by
  have fv1 : fv x₁ x₂ x₃ v = 1 := by simp [fv, v₁, v₂, v₃]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have t1 : ∑ j, (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl v) (.inl j) *
      S0 A x₁ x₂ x₃ (.inl j) (.inr 0) = -(N - 1) - (N - 6) / 2 := by
    have p : ∀ j, (S0 A x₁ x₂ x₃ * S0 A x₁ x₂ x₃) (.inl v) (.inl j) *
        S0 A x₁ x₂ x₃ (.inl j) (.inr 0) =
        -(if v = j then (N - 1) * bv x₁ x₂ x₃ j 0 else 0) -
          (1 / 2) * (fv x₁ x₂ x₃ j ^ 2 - x₁ j * fv x₁ x₂ x₃ j + x₂ j * fv x₁ x₂ x₃ j +
            x₃ j * fv x₁ x₂ x₃ j) := by
      intro j
      rw [h.sq_old, fv1]
      simp only [S0, fromBlocks_apply₁₂, of_apply, bv0]
      split_ifs <;> ring
    simp only [p, sum_sub_distrib, sum_neg_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum,
      sum_add_distrib, h.sum_one _ h.f_sq, h.x₁f, h.x₂f, h.x₃f, bv0, fv1, v₁, v₂, v₃]
    ring
  rw [t1]
  simp only [h.sq_new, Fin.sum_univ_four, fv1, v₁, v₂, v₃]
  simp [S0, Kmat]
  ring

/-- The final matrix: `S₀` with the arc from `v` to the first new vertex reversed. -/
theorem trace_final {v : Z} (v₁ : x₁ v = 1) (v₂ : x₂ v = 1) (v₃ : x₃ v = 1) :
    trace ((S0 A x₁ x₂ x₃ + (-2 : ℚ) • E (.inl v) (.inr 0)) *
        (S0 A x₁ x₂ x₃ + (-2 : ℚ) • E (.inl v) (.inr 0)) *
        ((S0 A x₁ x₂ x₃ + (-2 : ℚ) • E (.inl v) (.inr 0)) *
        (S0 A x₁ x₂ x₃ + (-2 : ℚ) • E (.inl v) (.inr 0)))) =
      N ^ 3 + 4 * N ^ 2 + 5 * N + 24 * gv A x₁ x₂ x₃ v := by
  have fv1 : fv x₁ x₂ x₃ v = 1 := by simp [fv, v₁, v₂, v₃]
  rw [reversal _ (fun i j => h.S0_skew i j) (by simp)
    (by simp only [S0, fromBlocks_apply₁₂, of_apply, bv0, fv1, v₁, v₂, v₃]; norm_num) N
    (by rw [h.sq_old, fv1]; simp) (by rw [h.sq_new_new]; simp), h.trace_S0, h.cube_S0 v₁ v₂ v₃]
  ring

end Removed
end TournamentDiamonds
