module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Convex.Hull

open Set Function
open scoped ENNReal
@[expose] public section
noncomputable section
namespace Cascade

abbrev Point (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

/-- Order r Tverberg points. Membership in a hull forces the part to be nonempty. -/
def T (X : Finset (Point d)) (r : ℕ) : Set (Point d) :=
  {x | ∃ A : Fin r → Set (Point d), (∀ i, A i ⊆ ↑X) ∧
    Pairwise (Disjoint on A) ∧ ∀ i, x ∈ convexHull ℝ (A i)}

open Classical in
def shifted (S : Set (Point d)) : ℝ≥0∞ :=
  if S.Nonempty then dimH S + 1 else 0

def prefixSum (X : Finset (Point d)) (r : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range r, shifted (T X (i + 1))

def CascadeConjecture : Prop :=
  ∀ (d : ℕ) (X : Finset (Point d)), (X.card : ℝ≥0∞) ≤ prefixSum X X.card

def PrefixConjecture : Prop :=
  ∀ (d : ℕ) (X : Finset (Point d)) (r : ℕ), 0 < r →
    prefixSum X r < X.card → (T X (r + 1)).Nonempty

/-- Bárány and Kalai, Conjecture 5.1, and Kalai's finite sum. -/
theorem cascade_false : ¬ CascadeConjecture := by sorry

/-- Kalai, Conjecture 2, 25 November 2017. -/
theorem prefix_false : ¬ PrefixConjecture := by sorry

end Cascade
