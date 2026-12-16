module

public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-! Euclidean operators, the sharp lower endpoint and the intertwining error. -/

noncomputable section
namespace Zhao
variable {K : Type} [RCLike K] {n d : ℕ}

abbrev V (K : Type) [RCLike K] (d : ℕ) := EuclideanSpace K (Fin d)

abbrev Op (K : Type) [RCLike K] (d : ℕ) := V K d →L[K] V K d

def endpoint (m : ℕ) : ℝ := (m - 1 : ℝ) / (4 * m)

def error (A : Op K d) (B : Op K n) (T : V K n →ₗᵢ[K] V K d) :=
  ‖A.comp T.toContinuousLinearMap - T.toContinuousLinearMap.comp B‖

end Zhao
end
