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
namespace Kiraly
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

/-- Each cross pair is colored. Both sides are finite and nonempty.
Every vertex sees every color and every monochromatic component cover has size ≥ b. -/
def Witness (k : ℕ) (b : ℝ) : Prop :=
  ∃ (L R C : Type) (_ : Fintype L) (_ : Fintype R) (_ : Fintype C)
    (_ : Nonempty L) (_ : Nonempty R) (f : L → R → C),
    Fintype.card C = k ∧ (∀ x i, ∃ y, f x y = i) ∧ (∀ y i, ∃ x, f x y = i) ∧
    ∀ T : Finset (Component f), Covers f T → b ≤ (T.card : ℝ)

end Kiraly

namespace Kiraly
/- For k = n + 3, coordinates are the auxiliary slot, two ordered stars
and n ordinary slots. A right vertex retains its entire permutation. -/
abbrev B (n : ℕ) := Option (Fin n)
abbrev C (n : ℕ) := Option (Option (B n))
abbrev Z (n : ℕ) := Fin (2*n + 3)
abbrev A (n : ℕ) := B n ⊕ Z n
abbrev L (n : ℕ) := Fin n ⊕ (C n × Z n)
abbrev R (n : ℕ) := Equiv.Perm (C n) × Z n

variable {n : ℕ}
def one : C n := some none
def two : C n := some (some none)
def ord (a : Fin n) : C n := some (some (some a))

def symbol (z : Z n) : C n → A n
  | none => .inr z
  | some none => .inl none
  | some (some a) => .inl a

def left : L n → C n → A n
  | .inl a, _ => .inl (some a)
  | .inr (i,z), h => if i = h then .inr z else .inl none

def right (y : R n) (i : C n) := symbol y.2 (y.1.symm i)

def color : L n → R n → C n
  | .inl a, (p,_) => p (ord a)
  | .inr (i,z), (p,w) =>
    if i = p none ∧ z = w then p none else if i = p one then p two else p one

def Agrees (f : L n → R n → C n) : Prop :=
  ∀ x y, left x (f x y) = right y (f x y)

def Spanning (f : L n → R n → C n) : Prop :=
  (∀ x i, ∃ y, f x y = i) ∧ (∀ y i, ∃ x, f x y = i)

def Minimum (f : L n → R n → C n) (b : ℕ) : Prop :=
  (∀ T, Covers f T → b ≤ T.card) ∧ ∃ T, Covers f T ∧ T.card = b

theorem canonical_spanning (n : ℕ) :
    Fintype.card (C n) = n + 3 ∧ Agrees (@color n) ∧ Spanning (@color n) := by sorry

theorem agreeing_exact (n : ℕ) (hn : 1 ≤ n) (f : L n → R n → C n) (hf : Agrees f) :
    Minimum f (2 * (n + 3) - 4) := by sorry

theorem canonical_exact (k : ℕ) (hk : 4 ≤ k) :
    Fintype.card (C (k - 3)) = k ∧ Spanning (@color (k - 3)) ∧
    Minimum (@color (k - 3)) (2 * k - 4) := by sorry

theorem constant_gap (k : ℕ) (hk : 1 ≤ k) : Witness k (2 * (k : ℝ) - 4) := by sorry

/-- Király's conjecture in Gyárfás–Király, arXiv:1604.02791v1, §4, p. 13. -/
theorem kiraly_lower_bound (k : ℕ) (hk : 1 ≤ k) :
    Witness k (2 * (k : ℝ) - 4 * Real.sqrt k) := by sorry

end Kiraly
