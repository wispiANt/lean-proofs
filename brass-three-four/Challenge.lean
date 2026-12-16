module

public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

open Finset Real
namespace Br34

/-- Every deletion budget is defeated by a finite Euclidean four-dimensional
configuration. The monochromatic pair attains the original diameter, so in
particular the diameter remains the same after deletion. -/
theorem brass_three_four (m : ℕ) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin 4))) (D : ℝ), 0 < D ∧
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) ∧
      ∀ T : Finset (EuclideanSpace ℝ (Fin 4)), T.card ≤ m →
        ∀ c : {x // x ∈ S ∧ x ∉ T} → Fin 3,
        ∃ x y, dist x.val y.val = D ∧ c x = c y := by
  sorry
end Br34
