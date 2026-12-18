module

public import SimultaneousCubes

public section

open Cubes

theorem exists_good (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, Good A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨four, good_four⟩
  | one => exact ⟨five, good_five⟩
  | more k ih _ =>
    obtain ⟨A, ha⟩ := ih
    exact ⟨extend (by omega) A 0, good_extend (by omega) ha 0⟩

theorem infinite_good (n : ℕ) (hn : 6 ≤ n) :
    Set.Infinite {A : Matrix (Fin n) (Fin n) ℤ | Good A} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have h : 4 ≤ m := by omega
  obtain ⟨A, ha⟩ := exists_good m h
  apply (Set.infinite_range_of_injective (injective_extend h A)).mono
  rintro _ ⟨t, rfl⟩
  exact good_extend h ha t

#print axioms exists_good
#print axioms infinite_good
