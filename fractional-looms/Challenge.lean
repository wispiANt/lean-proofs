module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Loom
open Finset
abbrev Family (V : Type) := Set (Finset V)
variable {V : Type}
def Hits (A : Family V) (s : Finset V) := ∀ e ∈ A, ∃ x ∈ e, x ∈ s
def Minimum (A : Family V) (k : ℕ) :=
  (∃ s, Hits A s ∧ s.card = k) ∧ ∀ s, Hits A s → k ≤ s.card
def Support (A : Family V) := ∀ x, ∃ e ∈ A, x ∈ e
structure Side (A B : Family V) (k : ℕ) : Prop where
  support : Support A
  lower : ∀ s, Hits A s → k ≤ s.card
  closed : ∀ s, s ∈ B ↔ Hits A s ∧ s.card = k

structure IsLoom [DecidableEq V] (A B : Family V) (k : ℕ) : Prop where
  positive : 0 < k
  left : Side A B k
  right : Side B A k
  orthogonal : ∀ a ∈ A, ∀ b ∈ B, (a ∩ b).card = 1

def Exact (A : Family V) (w : V → ℝ) := ∀ e ∈ A, ∑ x ∈ e, w x = 1
def Lower [Fintype V] (A : Family V) (q : ℝ) :=
  ∀ w : V → ℝ, (∀ x, 0 ≤ w x) → (∀ e ∈ A, 1 ≤ ∑ x ∈ e, w x) → q ≤ ∑ x, w x

structure Result [Fintype V] [DecidableEq V] (A B : Family V) (k j : ℕ) (q : ℝ) : Prop where
  loom : IsLoom A B k
  minA : Minimum A k
  minB : Minimum B k
  joint : Minimum (A ∪ B) j
  witness : ∃ w : V → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = q ∧ Exact (A ∪ B) w
  fracA : Lower A q
  fracB : Lower B q
  fracUnion : Lower (A ∪ B) q

def ExampleOf (n k j : ℕ) (q : ℝ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (A B : Family V),
    Fintype.card V = n ∧ Result A B k j q
end Loom
namespace Loom

theorem eight : ExampleOf 65 8 15 (15 / 2) := by sorry

theorem powers (t : ℕ) (ht : 0 < t) :
    ExampleOf (65 ^ t) (8 ^ t) (2 * 8 ^ t - 1) ((15 / 2) ^ t) := by sorry

end Loom
