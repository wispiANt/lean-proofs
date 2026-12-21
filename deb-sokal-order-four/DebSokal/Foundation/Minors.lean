module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Selected minors and diagonal scaling

Row and column selectors on `Fin s` turn an infinite real array into a finite matrix.
Scaling the rows and columns multiplies the determinant by the products of the selected
factors.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Triangles

abbrev Array2 := ℕ → ℕ → ℝ

def det {s : ℕ} (M : Array2) (r c : Fin s → ℕ) : ℝ :=
  (Matrix.of fun i j => M (r i) (c j)).det

theorem det_scaled {M N : Array2} {p q : ℕ → ℝ}
    (h : ∀ i j, M i j = p i * q j * N i j) {s : ℕ} (r c : Fin s → ℕ) :
    det M r c = (∏ i, p (r i)) * (∏ i, q (c i)) * det N r c := by
  let A := Matrix.of fun i j => N (r i) (c j)
  let B := Matrix.of fun i j => q (c j) * A i j
  have heq : (Matrix.of fun i j => M (r i) (c j)) =
      (Matrix.of fun i j => p (r i) * B i j) := by
    ext i j
    simp [A, B, h, mul_assoc]
  unfold det
  rw [heq, Matrix.det_mul_column, show B.det = _ from Matrix.det_mul_row (fun j => q (c j)) A,
    mul_assoc]

end Triangles
