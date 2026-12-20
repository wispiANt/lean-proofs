module

public import Gap335
public import Score335
public import Endpoint335

@[expose] public section

noncomputable section
open Classical SimpleGraph Matrix
namespace Trees335.Odd

/-- Scale numerator and denominator by the positive value w squared.
This identity does not require cancellation of the low pivot. -/
theorem scaled_pivot {w : ℝ} (hw : 0 < w) (z v f g p q : ℝ) :
    (-(Real.sqrt (4*w^2+z)*f + g)) * (-(Real.sqrt (4*w^2+z)*p + q)) /
      (4*w^2 + z - v) =
      (Real.sqrt (4 + z*(w⁻¹)^2)*f + w⁻¹*g) *
      (Real.sqrt (4 + z*(w⁻¹)^2)*p + w⁻¹*q) /
      (3 + (z - (v-w^2))*(w⁻¹)^2) := by
  have rad : Real.sqrt (4 + z*(w⁻¹)^2) = Real.sqrt (4*w^2+z)/w := by
    rw [show 4 + z*(w⁻¹)^2 = (4*w^2+z)/w^2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg w), Real.sqrt_sq hw.le]
  rw [rad, neg_mul_neg]
  conv_rhs => rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hw.ne')]
  congr 1 <;> field_simp; ring

variable {V : Type} [Fintype V] [DecidableEq V] {C : Set V} {s : ℕ}
    (x : Option (Fin s) ≃ C) {G : SimpleGraph V}

theorem pivot_link (G : SimpleGraph V) (a : ℝ) (i : Fin s) :
    residual G C a (x (some i)) (x none) =
    -(a*(direct x G i : ℝ) + (shared C G (x (some i)) (x none) : ℝ)) := by
  have ne : x (some i) ≠ x none := by simp
  simp only [residual, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne ne,
    gram_entry, internal, Matrix.submatrix_apply, adj, adjMatrix_apply, smul_eq_mul, direct]
  rw [G.adj_comm (x (some i)).val (x none).val]
  split <;> push_cast <;> ring

theorem pivot_high {m : ℕ} (tree : G.IsTree)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j))) {w z : ℝ}
    (root : w^2 = (m:ℝ)/(4*s+1)) (hy : 0 < 4*w^2+z) (i j : Fin s) :
    residual G C (Real.sqrt (4*w^2+z)) (x (some i)) (x (some j)) =
      (z • (1 : Matrix (Fin s) (Fin s) ℝ)) i j - highMatrix x G m i j := by
  by_cases eq : i = j
  · subst j
    rw [res_diag, Real.sq_sqrt hy.le, highMatrix_diag, ← root]
    simp
    ring
  · have ne : x (some i) ≠ x (some j) := by simp [eq]
    rw [highMatrix_off x G m eq]
    simp [residual, gram_entry, shared_entry C tree.isAcyclic, internal, adj,
      adjMatrix_apply, eq, ne, noHigh, links]

theorem pivot_shifted {m : ℕ} (tree : G.IsTree)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j))) {w z : ℝ}
    (hw : 0 < w) (root : w^2 = (m:ℝ)/(4*s+1)) (hy : 0 < 4*w^2+z) :
    pivot x G (Real.sqrt (4*w^2+z)) =
      z • (1 : Matrix (Fin s) (Fin s) ℝ) -
      shifted (highMatrix x G m) (fun i => (direct x G i : ℝ))
        (fun i => (shared C G (x (some i)) (x none) : ℝ)) (lowOffset x G m) z w⁻¹ := by
  ext i j
  rw [pivot, Matrix.of_apply, pivot_high x tree noHigh root hy,
    pivot_link x, pivot_link x, Real.sq_sqrt hy.le, scaled_pivot hw,
    Matrix.sub_apply, shifted, Matrix.of_apply, lowOffset_eq, ← root]
  ring

theorem shifted_count {m : ℕ} (tree : G.IsTree) (cover : G.IsVertexCover C)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j))) {w z : ℝ}
    (hw : 0 < w) (root : w^2 = (m:ℝ)/(4*s+1)) (hy : 0 < 4*w^2+z)
    (pivotPos : 0 < 4*w^2+z - outside C G (x none)) (i : Fin s) :
    z < ((positives G)[i.val]?.getD 0)^2 - (2*w)^2 ↔
    negDim (z • (1 : Matrix (Fin s) (Fin s) ℝ) -
      shifted (highMatrix x G m) (fun i => (direct x G i : ℝ))
        (fun i => (shared C G (x (some i)) (x none) : ℝ)) (lowOffset x G m) z w⁻¹)
        (i.val+1) := by
  have pos : 0 < (Real.sqrt (4*w^2+z))^2 - outside C G (x none) := by
    rw [Real.sq_sqrt hy.le]
    exact pivotPos
  rw [← residual_count_iff_getD C cover hy, pivot_count x G pos,
    pivot_shifted x tree noHigh hw root hy]

end Trees335.Odd
