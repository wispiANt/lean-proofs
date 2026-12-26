module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

namespace Four
abbrev Label := Fin 4
end Four

noncomputable section
namespace Four.Matrices
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {𝕜 : Type} [RCLike 𝕜] {d : ℕ} (A : Label → Matrix (Fin d) (Fin d) 𝕜)

def D : ℝ := (∑ σ : Equiv.Perm Label, ‖A (σ 0) * A (σ 1) * A (σ 2) * A (σ 3)‖) / 24
def W : ℝ := (∑ i, ∑ j, ∑ k, ∑ l, ‖A i * A j * A k * A l‖) / 256
def H : ℝ := (∑ i, ‖A i‖ ^ 4) / 4

def Comparison : Prop :=
  1024 * (W A - D A) ≥ H A - D A ∧ H A - D A ≥ 0 ∧ D A ≤ W A ∧
  (D A = W A ↔ d = 0 ∨
    ∃ (a : ℝ) (x : EuclideanSpace 𝕜 (Fin d)), 0 ≤ a ∧ ‖x‖ = 1 ∧
      ∀ i, ‖A i‖ = a ∧ (A i).toEuclideanLin x = (a : 𝕜) • x)

def Stability : Prop :=
  let ε := 1024 * (W A - D A)
  H A = 1 → ε < 1 →
    (∀ i, |‖A i‖ - 1| ≤ Real.sqrt ε) ∧
    ∃ y : EuclideanSpace 𝕜 (Fin d), ‖y‖ = 1 ∧
      ∀ i, ‖(A i).toEuclideanLin y - y‖ ≤ 4 * Real.sqrt ε

theorem comparison (h : ∀ i, (A i).PosSemidef) : Comparison A := by sorry

theorem stability (h : ∀ i, (A i).PosSemidef) : Stability A := by sorry

end Four.Matrices
