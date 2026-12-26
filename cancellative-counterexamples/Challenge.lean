module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace CancellableExamples

def Valid (r : ℕ) {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  (∀ E ∈ H, E.card = r) ∧
  ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, A ∪ B = A ∪ C → B = C

def P (r n : ℕ) : ℕ := ∏ j ∈ range r, ((n + j) / r)

theorem counterexample (r : ℕ) (hr : 8 ≤ r) :
    ∃ H : Finset (Finset (Fin (4*r-2))), Valid r H ∧ P r (4*r-2) < H.card := by sorry

theorem eventual (r : ℕ) (hr : 9 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ H : Finset (Finset (Fin n)), Valid r H ∧ P r n < H.card := by sorry

end CancellableExamples
