module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

@[expose] public section

open Matrix

def Good {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, 2 ≤ A i j) ∧
  A.det = 1 ∧
  (A.map (fun x => x ^ 3)).det = 1

namespace Cubes

def five : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2,3,4,3,2; 2,2,2,3,4; 2,4,5,4,4; 3,4,5,3,2; 5,4,3,4,7]

set_option maxHeartbeats 3000000 in
theorem five_cube : (five.map (fun x => x ^ 3)).det = 1 := by
  rw [det_succ_row_zero]
  simp only [det_succ_row_zero (n := 3), det_fin_three, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty]
  decide +kernel

variable {m : ℕ}

def select (s : Fin 2 → Fin m) : Matrix (Fin m) (Fin 2) ℤ :=
  of fun i j => if i = s j then 1 else 0

theorem pick {ι : Type} (B : Matrix ι (Fin m) ℤ) (s : Fin 2 → Fin m) :
    B * select s = of (fun i j => B i (s j)) := by
  ext i j
  simp [Matrix.mul_apply, select]

theorem shear (A : Matrix (Fin m) (Fin m) ℤ) (C : Matrix (Fin 2) (Fin m) ℤ)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (s : Fin 2 → Fin m) :
    (fromBlocks A (of fun i j => A i (s j)) C D).det =
      A.det * (-(of fun i j => C i (s j)) + D).det := by
  have h : (fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) (-(select s)) 0
      (1 : Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := by
    rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
  rw [← mul_one (fromBlocks _ _ _ _).det, ← h, ← det_mul, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, pick,
    neg_add_cancel, det_fromBlocks_zero₁₂]

def four : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2,2,5,5; 2,2,2,3; 3,5,2,5; 4,5,3,6]

theorem good_four : Good four := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  all_goals
    rw [det_succ_row_zero]
    simp only [det_fin_three, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    decide +kernel

set_option maxHeartbeats 3000000 in
theorem good_five : Good five := by
  refine ⟨?_, ?_, five_cube⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  rw [det_succ_row_zero]
  simp only [det_succ_row_zero (n := 3), det_fin_three, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty]
  decide +kernel

def first (h : 4 ≤ m) (j : Fin 2) : Fin m := ⟨j.val, by omega⟩

def rows (m t : ℕ) : Matrix (Fin 2) (Fin m) ℤ :=
  of fun i j =>
    if i = 0 then
      if j.val = 1 then 3 else if j.val = 2 then (t : ℤ) + 2 else 2
    else if j.val = 0 then 21 else if j.val = 1 then 17 else 2

def corner : Matrix (Fin 2) (Fin 2) ℤ := !![5,4; 23,18]

def extend (h : 4 ≤ m) (A : Matrix (Fin m) (Fin m) ℤ) (t : ℕ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks A (of fun i j => A i (first h j)) (rows m t) corner)

/-- The same column operation works after any entrywise transformation. -/
theorem det_extend (h : 4 ≤ m) (A : Matrix (Fin m) (Fin m) ℤ) (t : ℕ) (f : ℤ → ℤ) :
    ((extend h A t).map f).det =
      (A.map f).det * (-(!![2,3; 21,17] : Matrix (Fin 2) (Fin 2) ℤ).map f +
        corner.map f).det := by
  have hr : (of fun i j => rows m t i (first h j)) =
      (!![2,3; 21,17] : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← hr]
  let B := fromBlocks A (of fun i j => A i (first h j)) (rows m t) corner
  change (reindex finSumFinEquiv finSumFinEquiv (B.map f)).det = _
  rw [det_reindex_self]
  unfold B
  rw [fromBlocks_map]
  exact shear (A.map f) ((rows m t).map f) (corner.map f) (first h)

theorem good_extend (h : 4 ≤ m) {A : Matrix (Fin m) (Fin m) ℤ}
    (ha : Good A) (t : ℕ) : Good (extend h A t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := m) (n := 2)).surjective i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := m) (n := 2)).surjective j
    simp only [extend, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · exact ha.1 i j
    · exact ha.1 i (first h j)
    · change 2 ≤ rows m t i j
      simp only [rows, of_apply]
      split_ifs <;> omega
    · change 2 ≤ corner i j
      fin_cases i <;> fin_cases j <;> decide
  · change ((extend h A t).map id).det = 1
    rw [det_extend, show (A.map id).det = 1 from ha.2.1, one_mul, det_fin_two]
    decide +kernel
  · rw [det_extend, ha.2.2, one_mul, det_fin_two]
    decide +kernel

theorem injective_extend (h : 4 ≤ m) (A : Matrix (Fin m) (Fin m) ℤ) :
    Function.Injective (extend h A) := by
  intro t u he
  have he' := congrArg (fun B : Matrix (Fin (m+2)) (Fin (m+2)) ℤ =>
    B (finSumFinEquiv (Sum.inr (0 : Fin 2) : Fin m ⊕ Fin 2))
      (finSumFinEquiv (Sum.inl ⟨2, by omega⟩ : Fin m ⊕ Fin 2))) he
  simp only [extend, reindex_apply, submatrix_apply, Equiv.symm_apply_apply] at he'
  change (t : ℤ) + 2 = (u : ℤ) + 2 at he'
  omega

end Cubes
