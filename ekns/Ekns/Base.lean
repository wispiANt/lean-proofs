module
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
namespace EKNS

abbrev Word (n k : ℕ) := Fin n → Fin k

variable {n k : ℕ}

def Admissible (A : Finset (Word n k)) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, ∃ i, x i = y i) ∧
  ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ i = j ∧
    ∀ x : Word n k, x ∈ A ↔ x ∘ σ ∈ A

def Largest (A : Finset (Word n k)) : Prop :=
  Admissible A ∧ ∀ B : Finset (Word n k), Admissible B → B.card ≤ A.card

def OneSymbol (A : Finset (Word n k)) : Prop :=
  ∃ (a : Fin k) (U : Finset (Finset (Fin n))),
    (∀ s ∈ U, ∀ t ∈ U, ∃ i ∈ s, i ∈ t) ∧
    (∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ i = j ∧
      ∀ s : Finset (Fin n), s ∈ U ↔ s.map σ.toEmbedding ∈ U) ∧
    ∀ x : Word n k, x ∈ A ↔ ∃ s ∈ U, ∀ i ∈ s, x i = a

abbrev I := Fin 8
abbrev Mask := Finset I
abbrev Perm := Equiv.Perm I

end EKNS
