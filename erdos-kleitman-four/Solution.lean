module

public import EK.Main

@[expose] public section

open Finset

/-- Four forbidden members must be distinct. The first maximum allows the
empty set as one member, and the second excludes it. -/
theorem erdos_kleitman_four (k : ℕ) (hk : 1 ≤ k) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin (4*k + 1))),
      (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
        A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
        Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D → False) ∧ F.card = m}
      ((∑ j ∈ Icc (k + 1) (4*k + 1), (4*k + 1).choose j) +
        ((4*k + 1).choose k - (4*k + 1 - 2).choose k) +
        (if 3 ≤ k then (4*k + 1 - 2).choose (k - 3) else 0)) ∧
    IsGreatest {m : ℕ | ∃ F : Finset (Finset (Fin (4*k + 1))), ∅ ∉ F ∧
      (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
        A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
        Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D → False) ∧ F.card = m}
      ((∑ j ∈ Icc (k + 1) (4*k + 1), (4*k + 1).choose j) +
        ((4*k + 1).choose k - (4*k + 1 - 2).choose k) +
        (if 3 ≤ k then (4*k + 1 - 2).choose (k - 3) else 0)) :=
  EK.maximum k hk

/-- The complete family determined by two marked points. -/
theorem erdos_kleitman_four_equality (k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset (Fin (4*k + 1)))) :
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
        A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
        Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D → False) ∧
    F.card = ((∑ j ∈ Icc (k + 1) (4*k + 1), (4*k + 1).choose j) +
        ((4*k + 1).choose k - (4*k + 1 - 2).choose k) +
        (if 3 ≤ k then (4*k + 1 - 2).choose (k - 3) else 0)) ↔
      (∃ M : Finset (Fin (4*k + 1)), M.card = 2 ∧
        F = univ.powerset.filter fun S => k + 1 ≤ S.card + (S ∩ M).card) :=
  EK.equality hk F

/-- On five points one can also take three singletons and omit the
complementary pair. Neither extremal type contains the empty set. -/
theorem erdos_kleitman_four_equality_one (F : Finset (Finset (Fin 5))) :
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
        A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
        Disjoint A B → Disjoint A C → Disjoint A D →
        Disjoint B C → Disjoint B D → Disjoint C D → False) ∧ F.card = 28 ↔
      (∃ M : Finset (Fin 5), M.card = 2 ∧
        F = univ.powerset.filter fun S => 2 ≤ S.card + (S ∩ M).card) ∨
      (∃ T : Finset (Fin 5), T.card = 3 ∧
        F = univ.powerset.filter fun S =>
          (2 ≤ S.card ∨ (S.card = 1 ∧ S ⊆ T)) ∧ S ≠ univ \ T) :=
  EK.equality_one F
