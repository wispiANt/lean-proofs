module

public import EMC

@[expose] public section

open Finset

theorem erdos_matching_three (n k : ℕ) (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    (F : Finset (Finset (Fin n))) (hu : ∀ X ∈ F, X.card = k)
    (h : ¬ ∃ X ∈ F, ∃ Y ∈ F, ∃ Z ∈ F,
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) :
    F.card ≤ max ((3 * k - 1).choose k) (n.choose k - (n - 2).choose k) := by
  rw [← EMC.extremalSize_eq_max hk hn]
  exact (EMC.sharp hk hu h).1

theorem erdos_matching_three_equality (n k : ℕ) (hk : 1 ≤ k) (hn : 3 * k ≤ n)
    (F : Finset (Finset (Fin n))) (hu : ∀ X ∈ F, X.card = k)
    (h : ¬ ∃ X ∈ F, ∃ Y ∈ F, ∃ Z ∈ F,
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) :
    F.card = max ((3 * k - 1).choose k) (n.choose k - (n - 2).choose k) ↔
      (if n = 3 * k then
        ∃ i : Fin n, F = (univ.powersetCard k).filter (fun X => i ∉ X)
      else
        ∃ i j : Fin n, i ≠ j ∧ F = (univ.powersetCard k).filter (fun X => i ∈ X ∨ j ∈ X)) := by
  rw [← EMC.extremalSize_eq_max hk hn, (EMC.sharp hk hu h).2]
  simp only [EMC.ExtremalForm, ite_eq_right (not_lt.mpr hn)]
