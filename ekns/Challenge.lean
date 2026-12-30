module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Fin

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

theorem eight (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : Finset (Word 8 k), Largest A ∧ ¬ OneSymbol A := by sorry

theorem disproof :
    ¬ (∀ n k : ℕ, 1 ≤ n → 3 ≤ k → ∀ A : Finset (Word n k),
      Largest A → OneSymbol A) := by sorry

end EKNS
