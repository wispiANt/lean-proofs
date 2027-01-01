module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Order.Antichain

@[expose] public section

open Finset Polynomial Module
noncomputable section
namespace Frankl

abbrev Vertex (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Vertex n)

variable {n d : ℕ}

abbrev weight (n d k : ℕ) := max (n - d) (max k (n - k))

variable (F : Family n)

theorem weighted (hd : 2*d ≤ n) (ha : IsAntichain (· ⊆ ·) (F : Set (Vertex n)))
    (hv : ∀ S : Vertex n, S.card = d+1 → ¬ F.Shatters S) :
    (∑ A ∈ F, weight n d A.card) ≤ (n-d)*n.choose d := by
  sorry

theorem frankl (hd : 2*d ≤ n) (ha : IsAntichain (· ⊆ ·) (F : Set (Vertex n)))
    (hv : ∀ S : Vertex n, S.card = d+1 → ¬ F.Shatters S) :
    F.card ≤ n.choose d := by
  sorry

end Frankl
