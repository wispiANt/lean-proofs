module
public import Mathlib

@[expose] public section
open Finset
namespace LargeN
variable {n : ℕ}

def IsTournament (adj : Fin n → Fin n → Prop) : Prop :=
  (∀ u, ¬ adj u u) ∧ ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)

def IsPacking (adj : Fin n → Fin n → Prop) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ T ∈ P, ∃ x y z, adj x y ∧ adj y z ∧ adj x z ∧ T = {x, y, z}) ∧
  ∀ T ∈ P, ∀ U ∈ P, T ≠ U → #(T ∩ U) ≤ 1

def IsBalancedCyclicBlowup (adj : Fin n → Fin n → Prop) : Prop :=
  ∃ c : Fin n → Fin 3, (∀ i j, #{v | c v = i} ≤ #{v | c v = j} + 1) ∧
    ∀ u v, c v = c u + 1 → adj u v

end LargeN
