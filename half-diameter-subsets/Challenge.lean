module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The complex plane carries its usual Euclidean distance. -/
noncomputable section
open Finset Metric
open scoped Classical
namespace DL21

/-- Maximum cardinality avoiding the forbidden distance interval. -/
def best (X : Finset ℂ) : ℕ :=
  (X.powerset.filter fun Y => ∀ x ∈ Y, ∀ y ∈ Y, dist x y ∉ Set.Ioc (1/2 : ℝ) 1).sup
    Finset.card

/-- Minimum over unit-diameter configurations, used for n ≥ 2. -/
def g (n : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ X : Finset ℂ, X.card = n ∧ diam (X : Set ℂ) = 1 ∧ best X = b}

/-- All subsets of at most half the original diameter have size at most k. -/
def Cap (X : Finset ℂ) (k : ℕ) : Prop :=
  ∀ Y : Finset ℂ, Y ⊆ X → diam (Y : Set ℂ) ≤ diam (X : Set ℂ) / 2 → Y.card ≤ k

theorem construction (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Finset ℂ, X.card = 7*k-1 ∧ Cap X k := by
  sorry

theorem all_sizes (n : ℕ) :
    ∃ X : Finset ℂ, X.card = n ∧ Cap X ⌈((n : ℝ)+1)/7⌉₊ := by
  sorry

theorem upper_bound (n : ℕ) (hn : 2 ≤ n) :
    g n ≤ ⌈((n : ℝ)+1)/7⌉₊ := by
  sorry

theorem disproof :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ)/6 - C ≤ (g n : ℝ) := by
  sorry
end DL21
