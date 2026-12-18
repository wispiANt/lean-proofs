module

public import Nikiforov.Statement

@[expose] public section
open SimpleGraph Matrix Unitary Polynomial
open scoped Classical
noncomputable section
namespace Nikiforov
variable {n : ℕ}

/-- Singular values as the square roots of the roots of the Gram
characteristic polynomial, counted with algebraic multiplicity. -/
def singularValues (A : Matrix (Fin n) (Fin n) ℝ) :=
  (Aᵀ * A).charpoly.roots.map Real.sqrt

def matrixSchatten (p : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :=
  ((singularValues A).map (fun x => x ^ p)).sum ^ p⁻¹

theorem singularValues_eq {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsHermitian) :
    singularValues A = Finset.univ.val.map (fun i => |h.eigenvalues i|) := by
  have hs : Aᵀ = A := by simpa using h.eq
  have he : (A^2).charpoly = ∏ i, (X - C (h.eigenvalues i ^ 2)) := by
    conv_lhs =>
      rw [h.spectral_theorem, ← map_pow, conjStarAlgAut_apply, charpoly_mul_comm,
        ← Matrix.mul_assoc]
    simp [diagonal_pow, charpoly_diagonal]
  rw [singularValues, hs, ← pow_two, he, Polynomial.roots_prod]
  · simp [-map_pow, Real.sqrt_sq_eq_abs, Function.comp_def]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

theorem schatten_eq_matrix (p : ℝ) (G : SimpleGraph (Fin n)) :
    schatten p G = matrixSchatten p (G.adjMatrix ℝ) := by
  rw [matrixSchatten, singularValues_eq (G.isHermitian_adjMatrix ℝ), Multiset.map_map,
    schatten, energy, Finset.sum_eq_multiset_sum]
  rfl

end Nikiforov
