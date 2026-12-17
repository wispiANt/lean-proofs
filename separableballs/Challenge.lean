module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Hull

@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory Metric
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def totallySeparable {d N : ℕ} (c : Fin N → Space d) : Prop :=
  ∀ i j, i ≠ j → ∃ (e : Space d) (b : ℝ), ‖e‖ = 1 ∧
    (∀ x ∈ closedBall (c i) 1, ⟪x, e⟫ ≤ b) ∧
    (∀ x ∈ closedBall (c j) 1, b ≤ ⟪x, e⟫) ∧
    ∀ k, ∀ x ∈ ball (c k) 1, ⟪x, e⟫ ≠ b

def ballHull {d N : ℕ} (c : Fin N → Space d) : Set (Space d) :=
  convexHull ℝ (⋃ i, closedBall (c i) 1)

/-- Bezdek and Lángi, Conjecture 3. -/
theorem conjectureThree (d N : ℕ) (hd : 3 ≤ d) (hd' : d ≤ 41) (hN : 1 < N)
    (c : Fin N → Space d) (hc : totallySeparable c) (u : Space d) (hu : ‖u‖ = 1) :
    volume (ballHull (fun i : Fin N => (2 * (i.val : ℝ)) • u)) ≤
      volume (ballHull c) := by
  sorry

end SeparableBalls
