module

public import Bourin.Dominance
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge

@[expose] public section
noncomputable section
namespace Bourin
open Matrix Module TauCeti
open scoped Matrix
variable {n : ℕ}

abbrev Space (n : ℕ) := EuclideanSpace ℂ (Fin n)

def coords (T : Space n →ₗ[ℂ] Space n) : Mat n := toEuclideanLin.symm T

lemma coords_comp (S T : Space n →ₗ[ℂ] Space n) :
    coords (S ∘ₗ T) = coords S * coords T :=
  LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis (EuclideanSpace.basisFun (Fin n) ℂ).toBasis S T

lemma coords_unit (U : Space n ≃ₗᵢ[ℂ] Space n) :
    (coords U.toLinearMap)ᴴ * coords U.toLinearMap = 1 ∧
    coords U.toLinearMap * (coords U.toLinearMap)ᴴ = 1 := by
  have h : (coords U.toLinearMap)ᴴ = coords U.symm.toLinearMap := by
    apply toEuclideanLin.injective
    rw [toEuclideanLin_conjTranspose_eq_adjoint]
    simp [coords, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  have e : coords (LinearMap.id : Space n →ₗ[ℂ] Space n) = 1 :=
    LinearMap.toMatrix_id (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  rw [h, ← coords_comp, ← coords_comp]
  constructor <;> refine Eq.trans (congrArg coords ?_) e <;> ext x <;> simp

/-- The matrix spectrum uses the inverse of this index change. -/
def indices (n : ℕ) : Fin (finrank ℂ (Space n)) ≃ Fin n :=
  (finCongr finrank_euclideanSpace).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))

lemma spectrum_list (X : Mat n) (i : Fin (finrank ℂ (Space n))) :
    singular X (indices n i) = (toEuclideanLin X).singularValues i := by
  let j := finCongr (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n)) i
  have e : (toEuclideanLin X).singularValues i =
      (toEuclideanLin X).singularValues j := rfl
  rw [e, (toEuclideanLin X).singularValues_fin finrank_euclideanSpace j]
  unfold singular Matrix.IsHermitian.eigenvalues indices
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  unfold Matrix.IsHermitian.eigenvalues₀
  have gram_eq : toEuclideanLin (Xᴴ * X) =
      LinearMap.adjoint (toEuclideanLin X) ∘ₗ toEuclideanLin X := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    exact Matrix.toLin_mul (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis (EuclideanSpace.basisFun (Fin n) ℂ).toBasis _ _
  congr 1
  simp only [gram_eq, j]

lemma asGauge (g : Seminorm ℝ (Fin n → ℝ)) (hg : g.IsSymmetricGauge) : Gauge g where
  nn := fun x => apply_nonneg g x
  hom := fun c hc x => by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc]
  add := fun x y => map_add_le_add g x y
  perm := fun x σ => hg.map_comp_perm σ x
  signs := fun x y h => by
    have e : |x| = |y| := funext h
    rw [← hg.map_abs x, e, hg.map_abs]

set_option linter.unusedVariables false in
/-- Nonnegativity and definiteness are included to state the norm case.
The proof only needs the seminorm laws. -/
theorem cao (ν : Mat n → ℝ)
    (nn : ∀ X, 0 ≤ ν X) (definite : ∀ X, ν X = 0 ↔ X = 0)
    (triangle : ∀ X Y, ν (X + Y) ≤ ν X + ν Y)
    (hom : ∀ (c : ℂ) X, ν (c • X) = ‖c‖ * ν X)
    (inv : ∀ U V X : Mat n, Uᴴ * U = 1 → U * Uᴴ = 1 →
      Vᴴ * V = 1 → V * Vᴴ = 1 → ν (U * X * V) = ν X)
    {A B Z : Mat n} (pair : MonotonePair A B) (normal : Z * Zᴴ = Zᴴ * Z) :
    ν (A * Z * B) ≤ 2 * ν (Z * (A * B)) := by
  let p : Seminorm ℂ (Mat n) := Seminorm.of ν triangle hom
  let N : UnitarilyInvariantSeminorm ℂ (Space n) (Space n) :=
    { toSeminorm := p.comp toEuclideanLin.symm.toLinearMap
      map_linearIsometryEquiv_comp_comp' := by
        intro U V T
        change ν (coords _) = ν (coords T)
        simp only [coords_comp, ← Matrix.mul_assoc]
        exact inv _ _ _ (coords_unit U).1 (coords_unit U).2 (coords_unit V).1 (coords_unit V).2 }
  obtain ⟨g,hg,rep⟩ := N.exists_isSymmetricGauge_forall_map_eq
  let G := g.comp (LinearMap.funLeft ℝ ℝ (indices n))
  have eq (X : Mat n) : ν X = G (singular X) := by
    have h := rep (toEuclideanLin X)
    change ν (toEuclideanLin.symm (toEuclideanLin X)) = _ at h
    rw [LinearEquiv.symm_apply_apply] at h
    rw [h]
    exact congrArg g (funext fun i => (spectrum_list X i).symm)
  rw [eq, eq (Z * (A * B))]
  exact symmetric pair normal (asGauge G (hg.comp_funLeft (indices n)))

end Bourin
