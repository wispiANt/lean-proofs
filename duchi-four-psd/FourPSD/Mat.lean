module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import FourPSD.Local
public import FourPSD.End

@[expose] public section

/-! The operator result in matrix notation, with the Euclidean operator norm. -/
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

def op (i : Label) : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d) :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := 𝕜) (A i)

lemma positive (h : ∀ i, (A i).PosSemidef) (i : Label) : (op A i).IsPositive :=
  Matrix.isPositive_toEuclideanLin_iff.mpr (h i)

lemma comparison_of_op (h : Four.Comparison (op A)) : Comparison A := by
  have hz : Subsingleton (EuclideanSpace 𝕜 (Fin d)) ↔ d = 0 := by
    cases d with
    | zero => exact iff_of_true inferInstance rfl
    | succ d => exact iff_of_false (not_subsingleton _) (Nat.succ_ne_zero d)
  simp only [Four.Comparison, Four.D, Four.W, Four.H, op, ← map_mul,
    Matrix.l2_opNorm_toEuclideanCLM, hz] at h
  exact h

lemma stability_of_op (h : Four.Stability (op A)) : Stability A := by
  simp only [Four.Stability, Four.D, Four.W, Four.H, op, ← map_mul,
    Matrix.l2_opNorm_toEuclideanCLM] at h
  exact h

theorem comparison_of_refute (r : Refute) (h : ∀ i, (A i).PosSemidef) : Comparison A :=
  comparison_of_op A (comparison_of_gap (op A) (positive A h) (gap r (op A) (positive A h)))

theorem stability_of_refute (r : Refute) (h : ∀ i, (A i).PosSemidef) : Stability A :=
  stability_of_op A (stability_of_gap (op A) (positive A h) (gap r (op A) (positive A h)))

end Four.Matrices
