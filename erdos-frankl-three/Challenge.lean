module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open Finset
namespace ThreeWise

abbrev Family (n : ℕ) := Finset (Finset (Fin n))
variable {n : ℕ}

def Intersects (t : ℕ) (F : Family n) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F, ∀ Z ∈ F, t ≤ (X ∩ Y ∩ Z).card

def S (m a : ℕ) := ∑ j ∈ range (a+1), m.choose j

def value (n t a : ℕ) := 2^(n-t-3*a) * S (t+3*a) a

def radii (n t : ℕ) := (range (n-t+1)).filter fun a => 3*a ≤ n-t

def D (n t : ℕ) := (radii n t).sup (value n t)

def omissions (C : Finset (Fin n)) (a : ℕ) : Family n :=
  univ.filter fun X => (C \ X).card ≤ a

def OptimalForm (t : ℕ) (F : Family n) : Prop :=
  ∃ a ∈ radii n t, value n t a = D n t ∧
    ∃ C : Finset (Fin n), C.card = t+3*a ∧ F = omissions C a

/-- Manuscript Theorem 1. Proved as ThreeWise.theorem1. -/
def Theorem1 : Prop :=
  ∀ n t : ℕ, 1 ≤ t → t ≤ n →
    (∃ F : Family n, Intersects t F ∧ F.card = D n t) ∧
    ∀ F : Family n, Intersects t F →
      F.card ≤ D n t ∧ (F.card = D n t ↔ OptimalForm t F)

def Cross (u : ℕ) (F G H : Family n) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ G, ∀ Z ∈ H, (X ∪ Y ∪ Z).card ≤ u

def Admissible (u : ℕ) (F G H : Family n) : Prop :=
  F.Nonempty ∧ G.Nonempty ∧ H.Nonempty ∧ Cross u F G H

def ball (C : Finset (Fin n)) (a : ℕ) : Family n :=
  univ.filter fun X => (X ∩ C).card ≤ a

abbrev Params := ℕ × ℕ × ℕ × ℕ

def Balanced (u : ℕ) (p : Params) : Prop :=
  let (l,a,b,c) := p
  l+a+b+c = u ∧ max a (max b c) ≤ min a (min b c) + 1

instance (u : ℕ) (p : Params) : Decidable (Balanced u p) := by
  rcases p with ⟨l,a,b,c⟩
  unfold Balanced
  dsimp
  infer_instance

def params (u : ℕ) : Finset Params :=
  let I := range (u+1)
  (I ×ˢ I ×ˢ I ×ˢ I).filter (Balanced u)

def productValue (n : ℕ) (p : Params) :=
  let (l,a,b,c) := p
  8^l * S (n-l) a * S (n-l) b * S (n-l) c

def M (n u : ℕ) := (params u).sup (productValue n)

def Canonical (u : ℕ) (F G H : Family n) : Prop :=
  ∃ l a b c, (l,a,b,c) ∈ params u ∧ productValue n (l,a,b,c) = M n u ∧
    ∃ C : Finset (Fin n), C.card = n-l ∧ F = ball C a ∧ G = ball C b ∧ H = ball C c

def Right (F : Family n) : Prop :=
  ∀ X ∈ F, ∀ i ∈ X, ∀ j : Fin n, i < j → j ∉ X → insert j (X.erase i) ∈ F

def initial (n m : ℕ) := univ.filter fun i : Fin n => i.val < m

/-- Manuscript Theorem 2, including the position of the shifted block. Proved as ThreeWise.theorem2. -/
def Theorem2 : Prop :=
  ∀ n u : ℕ, u < n →
    (∃ F G H : Family n, Admissible u F G H ∧ F.card*G.card*H.card = M n u) ∧
    ∀ F G H : Family n, Admissible u F G H →
      F.card*G.card*H.card ≤ M n u ∧
      (F.card*G.card*H.card = M n u ↔ Canonical u F G H) ∧
      (Right F → Right G → Right H → F.card*G.card*H.card = M n u →
        ∃ l a b c, (l,a,b,c) ∈ params u ∧ productValue n (l,a,b,c) = M n u ∧
          F = ball (initial n (n-l)) a ∧ G = ball (initial n (n-l)) b ∧
          H = ball (initial n (n-l)) c)

theorem erdosFrankl : Theorem1 := by sorry

end ThreeWise
