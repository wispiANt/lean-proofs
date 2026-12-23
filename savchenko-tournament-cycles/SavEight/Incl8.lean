module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Inclusion and exclusion for closed walks of length 8

In a tournament two equal terms of a closed walk of length 8 are at cyclic distance 3 or 4.
So a walk repeats along a matching of 12 possible pairs. The variables `p i` and `q i` stand
for `x i = x (i + 3)` and `x i = x (i + 4)`. The organisation by rotations of the index set
follows `conjectures/SavchenkoSix/Repeated.lean` in `aliromman/math` (Apache-2.0), commit
`ef01461`, which does the case of length 6.

Portions Copyright 2026 Ali Romman, licensed under the Apache License 2.0 (see
`LICENSE-SavchenkoSix`). Changed: extended from length 6 to length 8 and to rational entries.
-/

namespace SavchenkoEight
open Finset Matrix

set_option maxRecDepth 100000 in
/-- The inclusion-exclusion over matchings, as a finite Boolean identity. -/
theorem matching_identity : ∀ p0 p1 p2 p3 p4 p5 p6 p7 q0 q1 q2 q3 : Bool, ((p0 && p3) || (p0 && p4) || (p0 && p5) || (p0 && q0) || (p0 && q3) || (p1 && p4) || (p1 && p5) || (p1 && p6) || (p1 && q0) || (p1 && q1) || (p2 && p5) || (p2 && p6) || (p2 && p7) || (p2 && q1) || (p2 && q2) || (p3 && p6) || (p3 && p7) || (p3 && q2) || (p3 && q3) || (p4 && p7) || (p4 && q0) || (p4 && q3) || (p5 && q0) || (p5 && q1) || (p6 && q1) || (p6 && q2) || (p7 && q2) || (p7 && q3) || (p0 && p2 && p6) || (p1 && p3 && p7) || (p2 && p4 && p0) || (p3 && p5 && p1) || (p4 && p6 && p2) || (p5 && p7 && p3) || (p6 && p0 && p4) || (p7 && p1 && p5)) = false →
    (!(p0 || p1 || p2 || p3 || p4 || p5 || p6 || p7 || q0 || q1 || q2 || q3)).toNat + (p0.toNat + p1.toNat + p2.toNat + p3.toNat + p4.toNat + p5.toNat + p6.toNat + p7.toNat + q0.toNat + q1.toNat + q2.toNat + q3.toNat) + ((p0 && p1 && p2).toNat + (p1 && p2 && p3).toNat + (p2 && p3 && p4).toNat + (p3 && p4 && p5).toNat + (p4 && p5 && p6).toNat + (p5 && p6 && p7).toNat + (p6 && p7 && p0).toNat + (p7 && p0 && p1).toNat) + ((p0 && p1 && q2).toNat + (p1 && p2 && q3).toNat + (p2 && p3 && q0).toNat + (p3 && p4 && q1).toNat + (p4 && p5 && q2).toNat + (p5 && p6 && q3).toNat + (p6 && p7 && q0).toNat + (p7 && p0 && q1).toNat) + ((p0 && q1 && q2).toNat + (p1 && q2 && q3).toNat + (p2 && q3 && q0).toNat + (p3 && q0 && q1).toNat + (p4 && q1 && q2).toNat + (p5 && q2 && q3).toNat + (p6 && q3 && q0).toNat + (p7 && q0 && q1).toNat) + ((q0 && q1 && q2).toNat + (q1 && q2 && q3).toNat + (q2 && q3 && q0).toNat + (q3 && q0 && q1).toNat) =
    1 + ((p0 && p1).toNat + (p1 && p2).toNat + (p2 && p3).toNat + (p3 && p4).toNat + (p4 && p5).toNat + (p5 && p6).toNat + (p6 && p7).toNat + (p7 && p0).toNat) + ((p0 && q1).toNat + (p1 && q2).toNat + (p2 && q3).toNat + (p3 && q0).toNat + (p4 && q1).toNat + (p5 && q2).toNat + (p6 && q3).toNat + (p7 && q0).toNat) + ((p0 && p6).toNat + (p1 && p7).toNat + (p2 && p0).toNat + (p3 && p1).toNat + (p4 && p2).toNat + (p5 && p3).toNat + (p6 && p4).toNat + (p7 && p5).toNat) + ((p0 && q2).toNat + (p1 && q3).toNat + (p2 && q0).toNat + (p3 && q1).toNat + (p4 && q2).toNat + (p5 && q3).toNat + (p6 && q0).toNat + (p7 && q1).toNat) + ((q0 && q1).toNat + (q1 && q2).toNat + (q2 && q3).toNat + (q3 && q0).toNat) + ((q0 && q2).toNat + (q1 && q3).toNat) + ((q0 && q1 && q2 && q3).toNat) := by
  decide +kernel

variable {V : Type*} [DecidableEq V]

/-- The product of the adjacency entries along a closed walk. -/
def walk (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := ∏ i, B (x i) (x (i + 1))

/-- Entries of a tournament's adjacency matrix. -/
structure IsAdj (B : Matrix V V ℚ) : Prop where
  bit : ∀ i j, B i j = 0 ∨ B i j = 1
  loop : ∀ i, B i i = 0
  digon : ∀ i j, B i j * B j i = 0

def rot (k : Fin 8) (x : Fin 8 → V) : Fin 8 → V := fun i => x (i + k)

omit [DecidableEq V] in
theorem walk_rot (B : Matrix V V ℚ) (k : Fin 8) (x : Fin 8 → V) : walk B (rot k x) = walk B x := by
  unfold walk rot
  have h := Equiv.prod_comp (Equiv.addRight k) (fun i => B (x i) (x (i + 1)))
  simp only [Equiv.coe_addRight, add_right_comm _ k 1] at h
  exact h

theorem ite_pattern {c : Prop} [Decidable c] {b : Bool} (w : ℚ) (h : b = true ↔ c) :
    (if c then w else 0) = (b.toNat : ℚ) * w := by
  split_ifs with hc
  · rw [h.mpr hc]; simp
  · have : b = false := by simpa using mt h.mp hc
    rw [this]; simp

/-- The equality pattern of a walk. -/
def e (x : Fin 8 → V) (i j : Fin 8) : Bool := decide (x i = x j)

theorem e_symm (x : Fin 8 → V) (i j : Fin 8) : e x i j = e x j i := by
  simp only [e, eq_comm]

def t_a (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 3 then walk B x else 0
def t_b (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 4 then walk B x else 0
def t_c (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 3 ∧ x 1 = x 4 then walk B x else 0
def t_d (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 3 ∧ x 1 = x 5 then walk B x else 0
def t_e (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 3 ∧ x 6 = x 1 then walk B x else 0
def t_f (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 3 ∧ x 2 = x 6 then walk B x else 0
def t_g (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 4 ∧ x 1 = x 5 then walk B x else 0
def t_h (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 4 ∧ x 2 = x 6 then walk B x else 0
def t_i (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 3 ∧ x 1 = x 4 ∧ x 2 = x 5 then walk B x else 0
def t_j (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 3 ∧ x 1 = x 4 ∧ x 2 = x 6 then walk B x else 0
def t_k (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 3 ∧ x 1 = x 5 ∧ x 2 = x 6 then walk B x else 0
def t_l (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ := if x 0 = x 4 ∧ x 1 = x 5 ∧ x 2 = x 6 then walk B x else 0
def t_m (B : Matrix V V ℚ) (x : Fin 8 → V) : ℚ :=
  if x 0 = x 4 ∧ x 1 = x 5 ∧ x 2 = x 6 ∧ x 3 = x 7 then walk B x else 0

theorem t_a_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_a B (rot k x) =
    ((e x 0 3).toNat + (e x 1 4).toNat + (e x 2 5).toNat + (e x 3 6).toNat + (e x 4 7).toNat + (e x 5 0).toNat + (e x 6 1).toNat + (e x 7 2).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_a, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot])

theorem t_b_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_b B (rot k x) =
    ((e x 0 4).toNat + (e x 1 5).toNat + (e x 2 6).toNat + (e x 3 7).toNat + (e x 4 0).toNat + (e x 5 1).toNat + (e x 6 2).toNat + (e x 7 3).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_b, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot])

theorem t_c_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_c B (rot k x) =
    ((e x 0 3 && e x 1 4).toNat + (e x 1 4 && e x 2 5).toNat + (e x 2 5 && e x 3 6).toNat + (e x 3 6 && e x 4 7).toNat + (e x 4 7 && e x 5 0).toNat + (e x 5 0 && e x 6 1).toNat + (e x 6 1 && e x 7 2).toNat + (e x 7 2 && e x 0 3).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_c, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot])

theorem t_d_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_d B (rot k x) =
    ((e x 0 3 && e x 1 5).toNat + (e x 1 4 && e x 2 6).toNat + (e x 2 5 && e x 3 7).toNat + (e x 3 6 && e x 4 0).toNat + (e x 4 7 && e x 5 1).toNat + (e x 5 0 && e x 6 2).toNat + (e x 6 1 && e x 7 3).toNat + (e x 7 2 && e x 0 4).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_d, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot])

theorem t_e_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_e B (rot k x) =
    ((e x 0 3 && e x 6 1).toNat + (e x 1 4 && e x 7 2).toNat + (e x 2 5 && e x 0 3).toNat + (e x 3 6 && e x 1 4).toNat + (e x 4 7 && e x 2 5).toNat + (e x 5 0 && e x 3 6).toNat + (e x 6 1 && e x 4 7).toNat + (e x 7 2 && e x 5 0).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_e, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot])

theorem t_f_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_f B (rot k x) =
    ((e x 0 3 && e x 2 6).toNat + (e x 1 4 && e x 3 7).toNat + (e x 2 5 && e x 4 0).toNat + (e x 3 6 && e x 5 1).toNat + (e x 4 7 && e x 6 2).toNat + (e x 5 0 && e x 7 3).toNat + (e x 6 1 && e x 0 4).toNat + (e x 7 2 && e x 1 5).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_f, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot])

theorem t_g_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_g B (rot k x) =
    ((e x 0 4 && e x 1 5).toNat + (e x 1 5 && e x 2 6).toNat + (e x 2 6 && e x 3 7).toNat + (e x 3 7 && e x 4 0).toNat + (e x 4 0 && e x 5 1).toNat + (e x 5 1 && e x 6 2).toNat + (e x 6 2 && e x 7 3).toNat + (e x 7 3 && e x 0 4).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_g, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot])

theorem t_h_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_h B (rot k x) =
    ((e x 0 4 && e x 2 6).toNat + (e x 1 5 && e x 3 7).toNat + (e x 2 6 && e x 4 0).toNat + (e x 3 7 && e x 5 1).toNat + (e x 4 0 && e x 6 2).toNat + (e x 5 1 && e x 7 3).toNat + (e x 6 2 && e x 0 4).toNat + (e x 7 3 && e x 1 5).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_h, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot])

theorem t_i_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_i B (rot k x) =
    ((e x 0 3 && e x 1 4 && e x 2 5).toNat + (e x 1 4 && e x 2 5 && e x 3 6).toNat + (e x 2 5 && e x 3 6 && e x 4 7).toNat + (e x 3 6 && e x 4 7 && e x 5 0).toNat + (e x 4 7 && e x 5 0 && e x 6 1).toNat + (e x 5 0 && e x 6 1 && e x 7 2).toNat + (e x 6 1 && e x 7 2 && e x 0 3).toNat + (e x 7 2 && e x 0 3 && e x 1 4).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_i, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot, and_assoc])

theorem t_j_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_j B (rot k x) =
    ((e x 0 3 && e x 1 4 && e x 2 6).toNat + (e x 1 4 && e x 2 5 && e x 3 7).toNat + (e x 2 5 && e x 3 6 && e x 4 0).toNat + (e x 3 6 && e x 4 7 && e x 5 1).toNat + (e x 4 7 && e x 5 0 && e x 6 2).toNat + (e x 5 0 && e x 6 1 && e x 7 3).toNat + (e x 6 1 && e x 7 2 && e x 0 4).toNat + (e x 7 2 && e x 0 3 && e x 1 5).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_j, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot, and_assoc])

theorem t_k_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_k B (rot k x) =
    ((e x 0 3 && e x 1 5 && e x 2 6).toNat + (e x 1 4 && e x 2 6 && e x 3 7).toNat + (e x 2 5 && e x 3 7 && e x 4 0).toNat + (e x 3 6 && e x 4 0 && e x 5 1).toNat + (e x 4 7 && e x 5 1 && e x 6 2).toNat + (e x 5 0 && e x 6 2 && e x 7 3).toNat + (e x 6 1 && e x 7 3 && e x 0 4).toNat + (e x 7 2 && e x 0 4 && e x 1 5).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_k, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot, and_assoc])

theorem t_l_rot (B : Matrix V V ℚ) (x : Fin 8 → V) : ∑ k, t_l B (rot k x) =
    ((e x 0 4 && e x 1 5 && e x 2 6).toNat + (e x 1 5 && e x 2 6 && e x 3 7).toNat + (e x 2 6 && e x 3 7 && e x 4 0).toNat + (e x 3 7 && e x 4 0 && e x 5 1).toNat + (e x 4 0 && e x 5 1 && e x 6 2).toNat + (e x 5 1 && e x 6 2 && e x 7 3).toNat + (e x 6 2 && e x 7 3 && e x 0 4).toNat + (e x 7 3 && e x 0 4 && e x 1 5).toNat : ℕ) * walk B x := by
  rw [Fin.sum_univ_eight]
  push_cast
  simp only [t_l, walk_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e, rot, and_assoc])

omit [DecidableEq V] in
theorem walk_ne_zero {B : Matrix V V ℚ} (hB : IsAdj B) {x : Fin 8 → V} (h : walk B x ≠ 0) :
    ∀ i, x i ≠ x (i + 1) ∧ x i ≠ x (i + 2) := by
  have h1 : ∀ i, B (x i) (x (i + 1)) ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp h i (mem_univ i)
  intro i
  constructor
  · intro e; apply h1 i; rw [← e]; exact hB.loop _
  · intro e
    have h2 := h1 (i + 1)
    rw [show i + 1 + 1 = i + 2 by omega, ← e] at h2
    exact mul_ne_zero (h1 i) h2 (hB.digon _ _)

omit [DecidableEq V] in
theorem walk_no_digon {B : Matrix V V ℚ} (hB : IsAdj B) {x : Fin 8 → V} (h : walk B x ≠ 0) :
    ∀ i j, ¬ (x i = x (j + 1) ∧ x (i + 1) = x j) := by
  have h1 : ∀ i, B (x i) (x (i + 1)) ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp h i (mem_univ i)
  rintro i j ⟨e1, e2⟩
  have h2 := h1 j
  rw [← e1, ← e2] at h2
  exact mul_ne_zero (h1 i) h2 (hB.digon _ _)

theorem pattern_false {x : Fin 8 → V} (h : ∀ i, x i ≠ x (i + 1) ∧ x i ≠ x (i + 2))
    (hd : ∀ i j, ¬ (x i = x (j + 1) ∧ x (i + 1) = x j)) :
    (((e x 0 3) && (e x 3 6)) || ((e x 0 3) && (e x 4 7)) || ((e x 0 3) && (e x 5 0)) || ((e x 0 3) && (e x 0 4)) || ((e x 0 3) && (e x 3 7)) || ((e x 1 4) && (e x 4 7)) || ((e x 1 4) && (e x 5 0)) || ((e x 1 4) && (e x 6 1)) || ((e x 1 4) && (e x 0 4)) || ((e x 1 4) && (e x 1 5)) || ((e x 2 5) && (e x 5 0)) || ((e x 2 5) && (e x 6 1)) || ((e x 2 5) && (e x 7 2)) || ((e x 2 5) && (e x 1 5)) || ((e x 2 5) && (e x 2 6)) || ((e x 3 6) && (e x 6 1)) || ((e x 3 6) && (e x 7 2)) || ((e x 3 6) && (e x 2 6)) || ((e x 3 6) && (e x 3 7)) || ((e x 4 7) && (e x 7 2)) || ((e x 4 7) && (e x 0 4)) || ((e x 4 7) && (e x 3 7)) || ((e x 5 0) && (e x 0 4)) || ((e x 5 0) && (e x 1 5)) || ((e x 6 1) && (e x 1 5)) || ((e x 6 1) && (e x 2 6)) || ((e x 7 2) && (e x 2 6)) || ((e x 7 2) && (e x 3 7)) || ((e x 0 3) && (e x 2 5) && (e x 6 1)) || ((e x 1 4) && (e x 3 6) && (e x 7 2)) || ((e x 2 5) && (e x 4 7) && (e x 0 3)) || ((e x 3 6) && (e x 5 0) && (e x 1 4)) || ((e x 4 7) && (e x 6 1) && (e x 2 5)) || ((e x 5 0) && (e x 7 2) && (e x 3 6)) || ((e x 6 1) && (e x 0 3) && (e x 4 7)) || ((e x 7 2) && (e x 1 4) && (e x 5 0))) = false := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have d0 := hd 0 4; have d1 := hd 1 5; have d2 := hd 2 6; have d3 := hd 3 7
  have t0 := hd 0 2; have t1 := hd 1 3; have t2 := hd 2 4; have t3 := hd 3 5
  have t4 := hd 4 6; have t5 := hd 5 7; have t6 := hd 6 0; have t7 := hd 7 1
  have s0 := hd 0 5; have s1 := hd 1 6; have s2 := hd 2 7; have s3 := hd 3 0
  have s4 := hd 4 1; have s5 := hd 5 2; have s6 := hd 6 3; have s7 := hd 7 4
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 d0 d1 d2 d3 t0 t1 t2 t3 t4 t5 t6 t7 s0 s1 s2 s3 s4 s5 s6 s7
  clear h hd
  simp only [e, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  all_goals grind

theorem injective_iff {x : Fin 8 → V} (h : ∀ i, x i ≠ x (i + 1) ∧ x i ≠ x (i + 2)) :
    decide (Function.Injective x) = !((e x 0 3) || (e x 1 4) || (e x 2 5) || (e x 3 6) || (e x 4 7) || (e x 5 0) || (e x 6 1) || (e x 7 2) || (e x 0 4) || (e x 1 5) || (e x 2 6) || (e x 3 7)) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  rw [Bool.eq_iff_iff]
  simp only [e, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_iff]
  constructor
  · intro hx
    simp only [hx.eq_iff]
    decide
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩, a10⟩, a11⟩
    intro i j hij
    by_contra hne
    revert hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | (simp only []; first | assumption | (exact Ne.symm (by assumption)) | tauto)

/-- Pointwise inclusion-exclusion. -/
theorem inclusion_exclusion {B : Matrix V V ℚ} (hB : IsAdj B) (x : Fin 8 → V) :
    (if Function.Injective x then walk B x else 0) =
    walk B x - ∑ k, t_a B (rot k x) - (1 / 2) * ∑ k, t_b B (rot k x)
      + ∑ k, t_c B (rot k x) + ∑ k, t_d B (rot k x) + ∑ k, t_e B (rot k x) + ∑ k, t_f B (rot k x)
      + (1 / 2) * ∑ k, t_g B (rot k x) + (1 / 4) * ∑ k, t_h B (rot k x)
      - ∑ k, t_i B (rot k x) - ∑ k, t_j B (rot k x) - ∑ k, t_k B (rot k x)
      - (1 / 2) * ∑ k, t_l B (rot k x) + t_m B x := by
  have hm : t_m B x = ((e x 0 4 && e x 1 5 && e x 2 6 && e x 3 7).toNat : ℕ) * walk B x := by
    exact ite_pattern _ (by simp [e, and_assoc])
  rw [hm]
  simp only [t_a_rot, t_b_rot, t_c_rot, t_d_rot, t_e_rot, t_f_rot, t_g_rot, t_h_rot, t_i_rot, t_j_rot, t_k_rot, t_l_rot]
  by_cases hw : walk B x = 0
  · simp [hw]
  have ha := walk_ne_zero hB hw
  have key := matching_identity (e x 0 3) (e x 1 4) (e x 2 5) (e x 3 6) (e x 4 7) (e x 5 0) (e x 6 1) (e x 7 2) (e x 0 4) (e x 1 5) (e x 2 6) (e x 3 7) (pattern_false ha (walk_no_digon hB hw))
  rw [← injective_iff ha] at key
  have key' := congrArg (Nat.cast : ℕ → ℚ) key
  rw [e_symm x 4 0, e_symm x 5 1, e_symm x 6 2, e_symm x 7 3]
  have hi : (if Function.Injective x then walk B x else 0) =
      ((decide (Function.Injective x)).toNat : ℕ) * walk B x := by
    split_ifs with h <;> simp [h]
  rw [hi]
  simp only [Bool.and_comm, Bool.and_left_comm] at key' ⊢
  push_cast at key' ⊢
  linear_combination (walk B x) * key'

end SavchenkoEight
