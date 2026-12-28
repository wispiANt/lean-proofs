module

public import Joined.InteriorBlockAverage
public import Joined.InteriorProjectionAverage
public import Joined.ProductDecomposition

@[expose] public section

open Finset Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {G E F : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Relabeling every configuration yields a permutation-equivariant average
of the conditional orthogonal projections. -/
theorem block_projection_relabel_equivariant (ρ : G → E →ₗ[ℝ] E)
    (hmul : ∀ g h, ρ (g*h) = (ρ g).comp (ρ h))
    (hadj : ∀ g, LinearMap.adjoint (ρ g) = ρ g⁻¹)
    (R : E →ₗ[ℝ] F) (H : Submodule ℝ F) (w : ℝ) (g : G) (f : E) :
    blockProjectionAverage (fun _ => w) (fun e => R.comp (ρ e)) (fun _ => H) (ρ g f) =
      ρ g (blockProjectionAverage (fun _ => w) (fun e => R.comp (ρ e)) (fun _ => H) f) := by
  let B := (LinearMap.adjoint R).comp (H.starProjection.toLinearMap.comp R)
  have he : blockProjectionAverage (fun _ => w) (fun e => R.comp (ρ e)) (fun _ => H) =
      w • blockConjugationSum ρ B := by
    simp only [blockProjectionAverage,blockConjugationSum,B,smul_sum,LinearMap.adjoint_comp,hadj,
      LinearMap.comp_assoc]
  rw [he,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    block_conjugation_sum_equivariant ρ hmul B g f]

def productPullRepresentation (m k n l : ℕ)
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :
    productSliceSpace m k n l →ₗ[ℝ] productSliceSpace m k n l :=
  productSlicePull g.1⁻¹ g.2⁻¹

private theorem product_pull_representation_mul {m k n l : ℕ}
    (g h : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :
    productPullRepresentation m k n l (g*h) =
      (productPullRepresentation m k n l g).comp (productPullRepresentation m k n l h) := by
  ext f ⟨X,Y⟩
  change f (mapSlice ((g*h).1⁻¹) X,mapSlice ((g*h).2⁻¹) Y) =
    f (mapSlice h.1⁻¹ (mapSlice g.1⁻¹ X),mapSlice h.2⁻¹ (mapSlice g.2⁻¹ Y))
  apply congrArg f
  apply Prod.ext <;> apply Subtype.ext <;> simp [mapSlice,mul_inv_rev,map_map] <;> rfl

private theorem product_pull_representation_adjoint {m k n l : ℕ}
    (g : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :
    LinearMap.adjoint (productPullRepresentation m k n l g) =
      productPullRepresentation m k n l g⁻¹ := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro f h
  simp only [PiLp.inner_apply]
  change (∑ Z : fullSlice m k × fullSlice n l,
    h Z * f (mapSlice g.1 Z.1,mapSlice g.2 Z.2)) =
    ∑ Z : fullSlice m k × fullSlice n l, h (mapSlice g.1⁻¹ Z.1,mapSlice g.2⁻¹ Z.2) * f Z
  exact Fintype.sum_equiv (Equiv.prodCongr (slicePerm g.1) (slicePerm g.2)) _ _ fun Z => by
    have hpair :
        (mapSlice g.1⁻¹ ((slicePerm g.1) Z.1),mapSlice g.2⁻¹ ((slicePerm g.2) Z.2)) = Z := by
      rcases Z with ⟨X,Y⟩
      apply Prod.ext <;> apply Subtype.ext <;> simp [mapSlice,slicePerm,map_map] <;> rfl
    change h Z * f (mapSlice g.1 Z.1,mapSlice g.2 Z.2) =
      h (mapSlice g.1⁻¹ ((slicePerm g.1) Z.1),mapSlice g.2⁻¹ ((slicePerm g.2) Z.2)) *
        f ((slicePerm g.1) Z.1,(slicePerm g.2) Z.2)
    rw [hpair]
    rfl

/-- For any fixed restriction and conditional projection, the uniformly
relabeled conditional operator is scalar on every product bidegree. -/
theorem product_block_projection_scalar {m k n l : ℕ}
    (R : productSliceSpace m k n l →ₗ[ℝ] F) (H : Submodule ℝ F) (w : ℝ) :
    ∀ i j : ℕ, ∃ c : ℝ, ∀ f ∈ productDegree m k n l i j,
      blockProjectionAverage (fun _ => w)
          (fun g => R.comp (productPullRepresentation m k n l g)) (fun _ => H) f = c • f := by
  apply product_slice_equivariant_scalar
  intro e d f
  exact block_projection_relabel_equivariant (productPullRepresentation m k n l)
    product_pull_representation_mul product_pull_representation_adjoint R H w (e⁻¹,d⁻¹) f

def slicePullRepresentation (m k : ℕ) (e : Equiv.Perm (Fin m)) :
    Last.Lev.E (univ : Finset (Fin m)) k →ₗ[ℝ] Last.Lev.E (univ : Finset (Fin m)) k :=
  slicePull e⁻¹

private theorem slice_pull_representation_mul {m k : ℕ} (g h : Equiv.Perm (Fin m)) :
    slicePullRepresentation m k (g*h) =
      (slicePullRepresentation m k g).comp (slicePullRepresentation m k h) := by
  ext f X
  change f (mapSlice (g*h)⁻¹ X) = f (mapSlice h⁻¹ (mapSlice g⁻¹ X))
  apply congrArg f
  apply Subtype.ext
  simp [mapSlice,mul_inv_rev,map_map]
  rfl

private theorem slice_pull_representation_adjoint {m k : ℕ} (g : Equiv.Perm (Fin m)) :
    LinearMap.adjoint (slicePullRepresentation m k g) = slicePullRepresentation m k g⁻¹ := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro f h
  simp only [PiLp.inner_apply]
  change (∑ X : fullSlice m k, h X * f (mapSlice g X)) =
    ∑ X : fullSlice m k, h (mapSlice g⁻¹ X) * f X
  exact Fintype.sum_equiv (slicePerm g) _ _ fun X => by
    have hx : mapSlice g⁻¹ (slicePerm g X) = X := by
      apply Subtype.ext
      simp [mapSlice,slicePerm,map_map]
    change h X * f (mapSlice g X) = h (mapSlice g⁻¹ (slicePerm g X)) * f (slicePerm g X)
    rw [hx]
    rfl

/-- The relabeled conditional operator on one slice is scalar on each
of the ambient slice degrees. -/
theorem slice_block_projection_scalar {m k : ℕ}
    (R : Last.Lev.E (univ : Finset (Fin m)) k →ₗ[ℝ] F) (H : Submodule ℝ F) (w : ℝ) :
    ∃ c : ℕ → ℝ, ∀ j, ∀ f ∈ L (univ : Finset (Fin m)) k j,
      blockProjectionAverage (fun _ => w)
        (fun g => R.comp (slicePullRepresentation m k g)) (fun _ => H) f = c j • f := by
  let T := blockProjectionAverage (fun _ => w)
    (fun g => R.comp (slicePullRepresentation m k g)) (fun _ => H)
  have hT (e : Equiv.Perm (Fin m)) (f : Last.Lev.E (univ : Finset (Fin m)) k) :
      T (slicePull e f) = slicePull e (T f) :=
    block_projection_relabel_equivariant (slicePullRepresentation m k)
      slice_pull_representation_mul slice_pull_representation_adjoint R H w e⁻¹ f
  exact slice_equivariant_scalar T (slice_equivariant_symmetric T hT) hT

end WindowSlices
