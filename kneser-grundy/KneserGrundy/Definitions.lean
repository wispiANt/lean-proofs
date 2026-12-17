module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Lattice.Nat

@[expose] public section
namespace KneserGrundy

abbrev Vertex (n r : ℕ) := {A : Finset (Fin n) // A.card = r}

def graph (n r : ℕ) : SimpleGraph (Vertex n r) where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {V : Type*} (G : SimpleGraph V) {k : ℕ}

def Covers (a b : V) : Prop := a = b ∨ G.Adj a b

def Legal (p : Fin k → V) : Prop :=
  Function.Injective p ∧ ∀ i, ∃ w, Covers G (p i) w ∧ ∀ j < i, ¬ Covers G (p j) w

def Dominates (p : Fin k → V) : Prop := ∀ w, ∃ i, Covers G (p i) w

noncomputable def grundy (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ p : Fin m → V, Legal G p ∧ Dominates G p}

end KneserGrundy
