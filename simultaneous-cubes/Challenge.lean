module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

def Good {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, 2 ≤ A i j) ∧
  A.det = 1 ∧
  (A.map (fun x => x ^ 3)).det = 1

theorem exists_good (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, Good A := by
  sorry

theorem infinite_good (n : ℕ) (hn : 6 ≤ n) :
    Set.Infinite {A : Matrix (Fin n) (Fin n) ℤ | Good A} := by
  sorry
