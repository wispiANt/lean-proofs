module
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto
@[expose] public section

open Finset
namespace EK
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

structure Blocks (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) where
  B : Fin r → Finset V
  sep : Pairwise (fun i j => Disjoint (B i) (B j))
  cover : ∀ x, ∃ i, x ∈ B i

variable (P : Blocks V r) (F : Finset (Finset V))

def Large (k : ℕ) := ∀ i, k ≤ (P.B i).card
def count (S : Finset V) (i : Fin r) := (S ∩ P.B i).card

def Matching (k : ℕ) := ∃ f : Fin k → Finset V,
  (∀ i, f i ∈ F) ∧ Pairwise (fun i j => Disjoint (f i) (f j))

def Witness (k : ℕ) (S : Finset V) := ∃ f : Fin k → Finset V,
  (∀ i, f i ∈ F) ∧ Pairwise (fun i j => Disjoint (f i) (f j)) ∧
  ∀ i, Disjoint S (f i)

structure Valid : Prop where
  proper : ∅ ∉ F
  free : ¬ Matching F (r+1)
  sat : ∀ S : Finset V, S.Nonempty → S ∉ F → Witness F r S
  inv : ∀ S T, count P S = count P T → (S ∈ F ↔ T ∈ F)

def Majority := (∀ i, ∃ k : ℕ, (P.B i).card = 2*k+1) ∧
  ∀ S, S ∈ F ↔ ∃ i, (P.B i).card < 2 * count P S i

def Star := ∃ j, (P.B j).card = r ∧ ∀ S, S ∈ F ↔ 0 < count P S j

def scaledMissing (k : ℕ) := 2^k * (univ \ F).card
def EqualSize (k : ℕ) := scaledMissing F k = 2^Fintype.card V

def Classification (k : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Blocks X k)
    (G : Finset (Finset X)), Large Q k → Valid Q G →
    scaledMissing G k ≤ 2^Fintype.card X ∧
    (EqualSize G k ↔ Majority Q G ∨ Star Q G)

def OnlyMajority (k n : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Blocks X k)
    (G : Finset (Finset X)), Large Q n → Valid Q G → EqualSize G k → Majority Q G

/-- Exact goal. The single cutoff precedes all choices of ground set and sizes. -/
def Main : Prop := ∃ R : ℕ, 2 ≤ R ∧ ∀ k ≥ R, Classification k ∧
  ∀ n, k ≤ n → (OnlyMajority k n ↔ k + 1 ≤ n)

theorem symmetric_threshold : Main := by sorry
end EK
