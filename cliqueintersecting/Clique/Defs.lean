module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Fin

@[expose] public section
open Finset
namespace Clique

abbrev Edge (n k : ℕ) := {e : Finset (Fin n) // e.card = k}
abbrev Graph (n k : ℕ) := Finset (Edge n k)

def block {n : ℕ} (k : ℕ) (A : Finset (Fin n)) : Graph n k :=
  univ.filter fun e => e.val ⊆ A

def Intersecting {n k : ℕ} (t : ℕ) (F : Finset (Graph n k)) : Prop :=
  ∀ G ∈ F, ∀ H ∈ F, ∃ A : Finset (Fin n), A.card = t ∧ block k A ⊆ G ∩ H

def Principal {n k : ℕ} (t : ℕ) (F : Finset (Graph n k)) : Prop :=
  ∃ A : Finset (Fin n), A.card = t ∧ ∀ G : Graph n k, G ∈ F ↔ block k A ⊆ G

end Clique
