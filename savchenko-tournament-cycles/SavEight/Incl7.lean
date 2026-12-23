module

public import SavEight.Incl8

@[expose] public section

/-!
# Inclusion and exclusion for closed walks of length 7
Portions Copyright 2026 Ali Romman. Apache-2.0 (LICENSE-SavchenkoSix).
Changed via the length-eight version to handle seven positions.

The same argument as in `Incl8.lean`. Two equal terms of a closed walk of length 7 in a tournament
are at cyclic distance 3.
-/

namespace SavchenkoEight
open Finset Matrix

theorem matching_identity7 : ∀ p0 p1 p2 p3 p4 p5 p6 : Bool, ((p0 && p3) || (p1 && p4) || (p2 && p5) || (p3 && p6) || (p4 && p0) || (p5 && p1) || (p6 && p2)) = false →
    (!(p0 || p1 || p2 || p3 || p4 || p5 || p6)).toNat + (p0.toNat + p1.toNat + p2.toNat + p3.toNat + p4.toNat + p5.toNat + p6.toNat) + ((p0 && p1 && p2).toNat + (p1 && p2 && p3).toNat + (p2 && p3 && p4).toNat + (p3 && p4 && p5).toNat + (p4 && p5 && p6).toNat + (p5 && p6 && p0).toNat + (p6 && p0 && p1).toNat) =
    1 + ((p0 && p1).toNat + (p1 && p2).toNat + (p2 && p3).toNat + (p3 && p4).toNat + (p4 && p5).toNat + (p5 && p6).toNat + (p6 && p0).toNat) + ((p0 && p5).toNat + (p1 && p6).toNat + (p2 && p0).toNat + (p3 && p1).toNat + (p4 && p2).toNat + (p5 && p3).toNat + (p6 && p4).toNat) := by
  decide +kernel

variable {V : Type*} [DecidableEq V]

def walk7 (B : Matrix V V ℚ) (x : Fin 7 → V) : ℚ := ∏ i, B (x i) (x (i + 1))

def rot7 (k : Fin 7) (x : Fin 7 → V) : Fin 7 → V := fun i => x (i + k)

omit [DecidableEq V] in
theorem walk7_rot (B : Matrix V V ℚ) (k : Fin 7) (x : Fin 7 → V) :
    walk7 B (rot7 k x) = walk7 B x := by
  unfold walk7 rot7
  have h := Equiv.prod_comp (Equiv.addRight k) (fun i => B (x i) (x (i + 1)))
  simp only [Equiv.coe_addRight, add_right_comm _ k 1] at h
  exact h

def e7 (x : Fin 7 → V) (i j : Fin 7) : Bool := decide (x i = x j)

def t7_a (B : Matrix V V ℚ) (x : Fin 7 → V) : ℚ := if x 0 = x 3 then walk7 B x else 0
def t7_c (B : Matrix V V ℚ) (x : Fin 7 → V) : ℚ := if x 0 = x 3 ∧ x 1 = x 4 then walk7 B x else 0
def t7_d (B : Matrix V V ℚ) (x : Fin 7 → V) : ℚ := if x 0 = x 3 ∧ x 5 = x 1 then walk7 B x else 0
def t7_i (B : Matrix V V ℚ) (x : Fin 7 → V) : ℚ := if x 0 = x 3 ∧ x 1 = x 4 ∧ x 2 = x 5 then walk7 B x else 0

theorem t7_a_rot (B : Matrix V V ℚ) (x : Fin 7 → V) : ∑ k, t7_a B (rot7 k x) =
    ((e7 x 0 3).toNat + (e7 x 1 4).toNat + (e7 x 2 5).toNat + (e7 x 3 6).toNat + (e7 x 4 0).toNat + (e7 x 5 1).toNat + (e7 x 6 2).toNat : ℕ) * walk7 B x := by
  rw [Fin.sum_univ_seven]
  push_cast
  simp only [t7_a, walk7_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e7, rot7])

theorem t7_c_rot (B : Matrix V V ℚ) (x : Fin 7 → V) : ∑ k, t7_c B (rot7 k x) =
    ((e7 x 0 3 && e7 x 1 4).toNat + (e7 x 1 4 && e7 x 2 5).toNat + (e7 x 2 5 && e7 x 3 6).toNat + (e7 x 3 6 && e7 x 4 0).toNat + (e7 x 4 0 && e7 x 5 1).toNat + (e7 x 5 1 && e7 x 6 2).toNat + (e7 x 6 2 && e7 x 0 3).toNat : ℕ) * walk7 B x := by
  rw [Fin.sum_univ_seven]
  push_cast
  simp only [t7_c, walk7_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e7, rot7])

theorem t7_d_rot (B : Matrix V V ℚ) (x : Fin 7 → V) : ∑ k, t7_d B (rot7 k x) =
    ((e7 x 0 3 && e7 x 5 1).toNat + (e7 x 1 4 && e7 x 6 2).toNat + (e7 x 2 5 && e7 x 0 3).toNat + (e7 x 3 6 && e7 x 1 4).toNat + (e7 x 4 0 && e7 x 2 5).toNat + (e7 x 5 1 && e7 x 3 6).toNat + (e7 x 6 2 && e7 x 4 0).toNat : ℕ) * walk7 B x := by
  rw [Fin.sum_univ_seven]
  push_cast
  simp only [t7_d, walk7_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e7, rot7])

theorem t7_i_rot (B : Matrix V V ℚ) (x : Fin 7 → V) : ∑ k, t7_i B (rot7 k x) =
    ((e7 x 0 3 && e7 x 1 4 && e7 x 2 5).toNat + (e7 x 1 4 && e7 x 2 5 && e7 x 3 6).toNat + (e7 x 2 5 && e7 x 3 6 && e7 x 4 0).toNat + (e7 x 3 6 && e7 x 4 0 && e7 x 5 1).toNat + (e7 x 4 0 && e7 x 5 1 && e7 x 6 2).toNat + (e7 x 5 1 && e7 x 6 2 && e7 x 0 3).toNat + (e7 x 6 2 && e7 x 0 3 && e7 x 1 4).toNat : ℕ) * walk7 B x := by
  rw [Fin.sum_univ_seven]
  push_cast
  simp only [t7_i, walk7_rot, add_mul]
  congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
  all_goals
    exact ite_pattern _ (by simp [e7, rot7, and_assoc])

omit [DecidableEq V] in
theorem walk7_ne_zero {B : Matrix V V ℚ} (hB : IsAdj B) {x : Fin 7 → V} (h : walk7 B x ≠ 0) :
    ∀ i, x i ≠ x (i + 1) ∧ x i ≠ x (i + 2) := by
  have h1 : ∀ i, B (x i) (x (i + 1)) ≠ 0 := fun i => Finset.prod_ne_zero_iff.mp h i (mem_univ i)
  intro i
  constructor
  · intro e; apply h1 i; rw [← e]; exact hB.loop _
  · intro e
    have h2 := h1 (i + 1)
    rw [show i + 1 + 1 = i + 2 by omega, ← e] at h2
    exact mul_ne_zero (h1 i) h2 (hB.digon _ _)

theorem pattern7_false {x : Fin 7 → V} (h : ∀ i, x i ≠ x (i + 1) ∧ x i ≠ x (i + 2)) :
    (((e7 x 0 3) && (e7 x 3 6)) || ((e7 x 1 4) && (e7 x 4 0)) || ((e7 x 2 5) && (e7 x 5 1)) || ((e7 x 3 6) && (e7 x 6 2)) || ((e7 x 4 0) && (e7 x 0 3)) || ((e7 x 5 1) && (e7 x 1 4)) || ((e7 x 6 2) && (e7 x 2 5))) = false := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  norm_num at h0 h1 h2 h3 h4 h5 h6
  clear h
  simp only [e7, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  all_goals grind

theorem injective7_iff {x : Fin 7 → V} (h : ∀ i, x i ≠ x (i + 1) ∧ x i ≠ x (i + 2)) :
    decide (Function.Injective x) = !((e7 x 0 3) || (e7 x 1 4) || (e7 x 2 5) || (e7 x 3 6) || (e7 x 4 0) || (e7 x 5 1) || (e7 x 6 2)) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  norm_num at h0 h1 h2 h3 h4 h5 h6
  rw [Bool.eq_iff_iff]
  simp only [e7, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_iff]
  constructor
  · intro hx
    simp only [hx.eq_iff]
    decide
  · rintro ⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
    intro i j hij
    by_contra hne
    revert hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | (simp only []; first | assumption | (exact Ne.symm (by assumption)) | tauto)

theorem inclusion_exclusion7 {B : Matrix V V ℚ} (hB : IsAdj B) (x : Fin 7 → V) :
    (if Function.Injective x then walk7 B x else 0) =
    walk7 B x - ∑ k, t7_a B (rot7 k x) + ∑ k, t7_c B (rot7 k x) + ∑ k, t7_d B (rot7 k x)
      - ∑ k, t7_i B (rot7 k x) := by
  simp only [t7_a_rot, t7_c_rot, t7_d_rot, t7_i_rot]
  by_cases hw : walk7 B x = 0
  · simp [hw]
  have ha := walk7_ne_zero hB hw
  have key := matching_identity7 (e7 x 0 3) (e7 x 1 4) (e7 x 2 5) (e7 x 3 6) (e7 x 4 0) (e7 x 5 1) (e7 x 6 2) (pattern7_false ha)
  rw [← injective7_iff ha] at key
  have key' := congrArg (Nat.cast : ℕ → ℚ) key
  have hi : (if Function.Injective x then walk7 B x else 0) =
      ((decide (Function.Injective x)).toNat : ℕ) * walk7 B x := by
    split_ifs with h <;> simp [h]
  rw [hi]
  simp only [Bool.and_comm, Bool.and_left_comm] at key' ⊢
  push_cast at key' ⊢
  linear_combination (walk7 B x) * key'

end SavchenkoEight
