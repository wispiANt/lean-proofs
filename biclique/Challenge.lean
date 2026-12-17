module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A coloring is a function on all cross pairs. Each color defines a graph
on the disjoint union. We count its connected components using Mathlib. -/
namespace Biclique
open SimpleGraph
variable {L R C A : Type}

def mono (f : L → R → C) (i : C) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl x, .inr y => f x y = i
    | .inr y, .inl x => f x y = i
    | _, _ => False
  symm := by constructor; intro a b; cases a <;> cases b <;> exact id
  loopless := by constructor; intro a; cases a <;> exact id

abbrev Component (f : L → R → C) := Σ i, (mono f i).ConnectedComponent

def Covers (f : L → R → C) (T : Finset (Component f)) : Prop :=
  ∀ v : L ⊕ R, ∃ p ∈ T, v ∈ p.2.supp

def Spanning (f : L → R → C) : Prop :=
  (∀ x i, ∃ y, f x y = i) ∧ (∀ y i, ∃ x, f x y = i)

def Sharp (k : ℕ) : Prop :=
  ∃ (L R C : Type) (_ : Fintype L) (_ : Fintype R) (_ : Fintype C)
    (_ : Nonempty L) (_ : Nonempty R) (f : L → R → C),
    Fintype.card C = k ∧ Spanning f ∧
    (∀ T, Covers f T → 2*k-1 ≤ T.card) ∧ ∃ T, Covers f T ∧ T.card = 2*k-1

def Obstruction (k : ℕ) : Prop :=
  ∃ (L R C A : Type) (_ : Fintype L) (_ : Fintype R) (_ : Fintype C)
    (_ : Fintype A) (_ : Nonempty L) (_ : Nonempty R) (l : L → C → A) (r : R → C → A),
    Fintype.card C = k ∧ (∀ x y, ∃! i, l x i = r y i) ∧
    (∀ x i, ∃ y, l x i = r y i) ∧ (∀ y i, ∃ x, l x i = r y i) ∧
    ∀ S : Finset (A × C), (∀ x, ∃ i, (l x i,i) ∈ S) →
      (∀ y, ∃ i, (r y i,i) ∈ S) → 2*k-1 ≤ S.card

def Budget (k b : ℕ) : Prop :=
  ∀ (L R C : Type) [Fintype L] [Fintype R] [Fintype C] [Nonempty L] [Nonempty R],
    Fintype.card C = k → ∀ f : L → R → C, Spanning f → ∃ T, Covers f T ∧ T.card ≤ b

def GyárfásLehel : Prop :=
  ∀ (L R C : Type) [Fintype L] [Fintype R] [Fintype C] [Nonempty L] [Nonempty R],
    2 ≤ Fintype.card C → ∀ f : L → R → C, ∃ T, Covers f T ∧ T.card ≤ 2*Fintype.card C-2

def small : ℕ := 8^100
def large : ℕ := 11^100
def rank : ℕ := 100*small*large

theorem universal [Fintype C] (f : L → R → C) (x : L) (y : R) :
    ∃ T, Covers f T ∧ T.card ≤ 2 * Fintype.card C - 1 := by sorry

theorem words (M : ℕ) (h : 100*rank^2 ≤ M) :
    Obstruction (rank*small*M) := by sorry

theorem progression (M : ℕ) (h : 100*rank^2 ≤ M) :
    Sharp (rank*small*M) := by sorry

theorem counterexample : ¬ GyárfásLehel := by sorry

theorem eventual : ∃ K : ℕ, 4 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    IsLeast {b | Budget k b} (2*k-1) ∧ Sharp k := by sorry

end Biclique
