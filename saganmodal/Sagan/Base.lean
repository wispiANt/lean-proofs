module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Sagan.Defs
@[expose] public section
namespace Sagan
open Finset

abbrev level (c : List ℕ) (n : ℕ) := {x : List ℕ // Member c x ∧ x.sum = n}

def Up (c : List ℕ) (n : ℕ) : Prop :=
  ∃ f : level c n → level c (n+1), Function.Injective f ∧ ∀ x, Covers c x.val (f x).val

def Down (c : List ℕ) (n : ℕ) : Prop :=
  ∃ f : level c (n+1) → level c n, Function.Injective f ∧ ∀ x, Covers c (f x).val x.val

def LC (a : ℤ → ℚ) : Prop :=
  ∀ i j : ℤ, i ≤ j → a i * a (j+1) ≤ a (i+1) * a j

def win (h : ℕ) (a : ℤ → ℚ) (n : ℤ) : ℚ :=
  ∑ i ∈ range h, a (n - i - 1)

def wt (t : ℚ) (i : ℕ) : ℚ := if i = 0 then t else 1

def Transport : Prop :=
  ∀ (h : ℕ) (a : ℤ → ℚ) (n : ℤ) (t : ℚ) (x y : ℕ → ℚ),
  (∀ i, 0 ≤ a i) → LC a → 0 ≤ t → t ≤ 1 →
  (∀ i < h, 0 ≤ x i ∧ x i ≤ a (n-i-1)) →
  (∀ i < h, 0 ≤ y i ∧ y i ≤ a (n-i)) →
  (∀ i < h, x i * a (n-i) ≤ y i * a (n-i-1)) →
  (∀ i, i+1 < h → x i ≤ y (i+1)) →
  (∑ i ∈ range h, x i) * (∑ i ∈ range h, wt t i * a (n-i)) ≤
  (∑ i ∈ range h, wt t i * y i) * win h a n

theorem hallPilot {A B : Type} [Finite A] [DecidableEq B] (s : A → Finset B)
    (h : ∀ u : Finset A, u.card ≤ (u.biUnion s).card) :
    ∃ f : A → B, Function.Injective f ∧ ∀ x, f x ∈ s x :=
  (Finset.all_card_le_biUnion_card_iff_existsInjective' s).mp h

end Sagan
