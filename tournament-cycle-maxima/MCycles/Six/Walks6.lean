module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Closed walks of length 6 with six different vertices

In a tournament two equal terms of a closed walk of length 6 are opposite: `x i = x (i + 3)`. The
three possible coincidences are independent, so inclusion and exclusion has eight terms.

The method follows `conjectures/SavchenkoSix/Repeated.lean` and `TupleSums.lean` in
`aliromman/math` (Apache-2.0), commit `ef01461`, whose repeated count already covers arbitrary tournaments.

Portions Copyright 2026 Ali Romman, licensed under the Apache License 2.0 (see
`LICENSE-SavchenkoSix`). Changed: rational entries and shorter bookkeeping.
-/

namespace SixGap
open Finset Matrix

variable {V : Type*}

/-- Entries of a tournament's adjacency matrix. -/
structure IsAdj (B : Matrix V V ℚ) : Prop where
  bit : ∀ i j, B i j = 0 ∨ B i j = 1
  loop : ∀ i, B i i = 0
  digon : ∀ i j, B i j * B j i = 0

/-- The product of the adjacency entries along a closed walk. -/
def walk6 (B : Matrix V V ℚ) (x : Fin 6 → V) : ℚ := ∏ i, B (x i) (x (i + 1))

def rot6 (k : Fin 6) (x : Fin 6 → V) : Fin 6 → V := fun i => x (i + k)

theorem walk6_rot (B : Matrix V V ℚ) (k : Fin 6) (x : Fin 6 → V) :
    walk6 B (rot6 k x) = walk6 B x := by
  unfold walk6 rot6
  have h := Equiv.prod_comp (Equiv.addRight k) (fun i => B (x i) (x (i + 1)))
  simp only [Equiv.coe_addRight, add_right_comm _ k 1] at h
  exact h

theorem walk6_ne_zero {B : Matrix V V ℚ} (hB : IsAdj B) {x : Fin 6 → V} (h : walk6 B x ≠ 0) :
    ∀ i, x i ≠ x (i + 1) ∧ x i ≠ x (i + 2) := by
  have h1 : ∀ i, B (x i) (x (i + 1)) ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp h i (mem_univ i)
  intro i
  constructor
  · intro e; apply h1 i; rw [← e]; exact hB.loop _
  · intro e
    have h2 := h1 (i + 1)
    rw [show i + 1 + 1 = i + 2 by omega, ← e] at h2
    exact mul_ne_zero (h1 i) h2 (hB.digon _ _)

theorem injective6_iff {x : Fin 6 → V} (h : ∀ i, x i ≠ x (i + 1) ∧ x i ≠ x (i + 2)) :
    Function.Injective x ↔ x 0 ≠ x 3 ∧ x 1 ≠ x 4 ∧ x 2 ≠ x 5 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5
  norm_num at h0 h1 h2 h3 h4 h5
  constructor
  · intro hx
    simp only [ne_eq, hx.eq_iff]
    decide
  · rintro ⟨a0, a1, a2⟩
    intro i j hij
    by_contra hne
    revert hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hne | (simp only []; first | assumption | (exact Ne.symm (by assumption)) | tauto)

variable [DecidableEq V]

def t6_a (B : Matrix V V ℚ) (x : Fin 6 → V) : ℚ := if x 0 = x 3 then walk6 B x else 0
def t6_c (B : Matrix V V ℚ) (x : Fin 6 → V) : ℚ := if x 0 = x 3 ∧ x 1 = x 4 then walk6 B x else 0
def t6_i (B : Matrix V V ℚ) (x : Fin 6 → V) : ℚ :=
  if x 0 = x 3 ∧ x 1 = x 4 ∧ x 2 = x 5 then walk6 B x else 0

set_option linter.unusedTactic false in
open scoped Classical in
theorem inclusion_exclusion6 {B : Matrix V V ℚ} (hB : IsAdj B) (x : Fin 6 → V) :
    (if Function.Injective x then walk6 B x else 0) = walk6 B x
      - (t6_a B x + t6_a B (rot6 1 x) + t6_a B (rot6 2 x))
      + (t6_c B x + t6_c B (rot6 1 x) + t6_c B (rot6 2 x)) - t6_i B x := by
  have r : ∀ k i, rot6 k x i = x (i + k) := fun _ _ => rfl
  simp only [t6_a, t6_c, t6_i, walk6_rot, r]
  norm_num
  by_cases hw : walk6 B x = 0
  · simp [hw]
  simp only [injective6_iff (walk6_ne_zero hB hw), eq_comm (a := x 3) (b := x 0)]
  by_cases a : x 0 = x 3 <;> by_cases b : x 1 = x 4 <;> by_cases c : x 2 = x 5 <;>
    (simp [a, b, c]; try ring)

variable [Fintype V]

omit [DecidableEq V] in
theorem sum_rot6 (f : (Fin 6 → V) → ℚ) (k : Fin 6) : ∑ x, f (rot6 k x) = ∑ x, f x :=
  ((Equiv.addRight k).symm.arrowCongr (Equiv.refl V)).sum_comp f

omit [DecidableEq V] in
theorem sum_cons (n : ℕ) (f : (Fin (n + 1) → V) → ℚ) :
    ∑ x, f x = ∑ a, ∑ p : Fin n → V, f (Fin.cons a p) := by
  simpa [Fin.consEquiv, Fintype.sum_prod_type] using
    ((Fin.consEquiv (fun _ ↦ V)).sum_comp f).symm

omit [DecidableEq V] in
theorem sum_six (g : V → V → V → V → V → V → ℚ) :
    ∑ x : Fin 6 → V, g (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, g a b c d p q := by
  simp only [sum_cons, Fintype.sum_unique]
  rfl

def w6 (B : Matrix V V ℚ) (a b c d p q : V) : ℚ :=
  B a b * B b c * B c d * B d p * B p q * B q a

omit [Fintype V] [DecidableEq V] in
theorem walk6_eq (B : Matrix V V ℚ) (x : Fin 6 → V) :
    walk6 B x = w6 B (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  unfold walk6 w6
  rw [Fin.prod_univ_six]; rfl

omit [DecidableEq V] in
theorem cube_entry (B : Matrix V V ℚ) (a b : V) :
    (B * B * B) a b = ∑ x, ∑ y, B a x * B x y * B y b := by
  simp only [Matrix.mul_apply, sum_mul]; exact sum_comm

omit [DecidableEq V] in
theorem sum6_t (B : Matrix V V ℚ) :
    ∑ x, walk6 B x = ∑ a, ∑ d, (B * B * B) a d * (B * B * B) d a := by
  simp only [walk6_eq]
  rw [sum_six (fun a b c d p q => w6 B a b c d p q)]
  simp only [cube_entry, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  symm
  rw [sum_comm]; apply sum_congr rfl; intro b _
  rw [sum_comm]; apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  unfold w6; ring

theorem sum6_a (B : Matrix V V ℚ) : ∑ x, t6_a B x = ∑ a, (B * B * B) a a ^ 2 := by
  simp only [t6_a, walk6_eq]
  rw [sum_six (fun a b c d p q => if a = d then w6 B a b c d p q else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [pow_two, cube_entry, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro q _
  unfold w6; ring

theorem sum6_c {B : Matrix V V ℚ} (sq : ∀ a b, B a b * B a b = B a b) :
    ∑ x, t6_c B x = ∑ a, ∑ b, B a b * (B * B) b a ^ 2 := by
  simp only [t6_c, walk6_eq, ite_and]
  rw [sum_six (fun a b c d p q => if a = d then if b = p then w6 B a b c d p q else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [pow_two, Matrix.mul_apply, sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  apply sum_congr rfl; intro q _
  unfold w6
  linear_combination (B b c * B c a * B b q * B q a) * sq a b

theorem sum6_i {B : Matrix V V ℚ} (sq : ∀ a b, B a b * B a b = B a b) :
    ∑ x, t6_i B x = ∑ a, (B * B * B) a a := by
  simp only [t6_i, walk6_eq, ite_and]
  rw [sum_six (fun a b c d p q =>
    if a = d then if b = p then if c = q then w6 B a b c d p q else 0 else 0 else 0)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [cube_entry]
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  apply sum_congr rfl; intro c _
  unfold w6
  linear_combination (B b c * B c a * B b c * B c a) * sq a b + (B a b * B c a * B c a) * sq b c
    + (B a b * B b c) * sq c a

open scoped Classical in
/-- Closed walks of length 6 through six different vertices, in terms of powers of `B`. -/
theorem sum_injective6 {B : Matrix V V ℚ} (hB : IsAdj B) :
    ∑ x, (if Function.Injective x then walk6 B x else 0) =
    ∑ a, ∑ d, (B * B * B) a d * (B * B * B) d a - 3 * ∑ a, (B * B * B) a a ^ 2
      + 3 * ∑ a, ∑ b, B a b * (B * B) b a ^ 2 - ∑ a, (B * B * B) a a := by
  have sq : ∀ a b, B a b * B a b = B a b := fun a b => by
    rcases hB.bit a b with e | e <;> rw [e] <;> norm_num
  simp only [inclusion_exclusion6 hB, sum_add_distrib, sum_sub_distrib, sum_rot6]
  rw [sum6_t, sum6_a, sum6_c sq, sum6_i sq]; ring

end SixGap
