module

public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Independent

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

/-- Hereditary ordinary general position, including small configurations. -/
def GeneralPosition (X : Finset (Point d)) : Prop :=
  ∀ Y : Finset (Point d), Y ⊆ X → Y.card ≤ d + 1 →
    AffineIndependent ℝ (fun y : ↥Y => (y : Point d))

def ReayBound (X : Finset (Point d)) : Prop :=
  ∀ r k : ℕ, 1 ≤ r → (r - 1) * (d + 1) + k + 1 ≤ X.card →
    (T X r).Nonempty ∧ (↑(min k d) : ℝ≥0∞) ≤ dimH (T X r)

def KalaiBound (X : Finset (Point d)) : Prop :=
  (X.card : ℝ≥0∞) ≤ prefixSum X X.card

def ReayGeneralPosition : Prop :=
  ∀ (d : ℕ) (X : Finset (Point d)), GeneralPosition X → ReayBound X

def KalaiGeneralPosition : Prop :=
  ∀ (d : ℕ) (X : Finset (Point d)), GeneralPosition X → KalaiBound X

theorem reay_general_position : ReayGeneralPosition := by sorry

theorem kalai_general_position : KalaiGeneralPosition := by sorry

end Cascade
