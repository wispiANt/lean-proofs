module

public import Joined.InteriorBalancedTest
public import Joined.InteriorPairPlacement
public import Joined.InteriorRelabeledProjection
public import Joined.InteriorRestrictedTransfer
public import Joined.InteriorRowBlocks

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

abbrev SliceSpace (m k : ℕ) := E (univ : Finset (Fin m)) k

noncomputable def conditionalSliceKernel {m k b : ℕ} (hb : 0 < b) :
    EuclideanSpace ℝ (BlockRows m k b hb) →ₗ[ℝ] EuclideanSpace ℝ (BlockRows m k b hb) :=
  finiteKernelMap (tensorKernel (balancedProjectionKernel (k := k) hb))

noncomputable def conditionalSliceSpace {m k b : ℕ} (hb : 0 < b) :
    Submodule ℝ (EuclideanSpace ℝ (BlockRows m k b hb)) :=
  LinearMap.range (conditionalSliceKernel hb)

theorem conditional_slice_projection {m k b : ℕ} (hb : 0 < b)
    (f : EuclideanSpace ℝ (BlockRows m k b hb)) :
    (conditionalSliceSpace hb).starProjection f = conditionalSliceKernel hb f := by
  symm
  apply tensor_kernel_is_projection
  · intro i x y
    unfold balancedProjectionKernel
    have h := starProjection_kernel_symmetric
      (L (balancedBlock m b hb i) (balancedPart k b i) 1) x y
    unfold operatorKernel at h ⊢
    simpa only [ContinuousLinearMap.coe_coe,degree_starProjection] using h
  · intro i x y
    unfold balancedProjectionKernel
    have h := starProjection_kernel_idempotent
      (L (balancedBlock m b hb i) (balancedPart k b i) 1) x y
    unfold operatorKernel at h ⊢
    simpa only [ContinuousLinearMap.coe_coe,degree_starProjection] using h

noncomputable def relabeledBlockRow {m k b : ℕ} {hb : 0 < b}
    (e : Equiv.Perm (Fin m)) (X : BlockRows m k b hb) : fullSlice m k :=
  mapSlice e⁻¹ (assembleBlockRow X)

noncomputable def relabeledSliceRestriction {m k b : ℕ} (hb : 0 < b)
    (e : Equiv.Perm (Fin m)) :
    SliceSpace m k →ₗ[ℝ] EuclideanSpace ℝ (BlockRows m k b hb) where
  toFun f := WithLp.toLp 2 fun X => f (relabeledBlockRow e X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem card_fullSlice (m k : ℕ) : Fintype.card (fullSlice m k) = m.choose k := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem nonempty_blockRows {m k b : ℕ} (hb : 0 < b) (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m) :
    Nonempty (BlockRows m k b hb) := by
  classical
  refine ⟨fun i => Classical.choice ?_⟩
  have h := (balanced_slice_fractions hlarge hhalf i).2.1.le
  rw [← balanced_block_card m b hb i] at h
  exact (powersetCard_nonempty.mpr h).coe_sort

theorem relabeled_slice_marginal {m k b : ℕ} (hb : 0 < b) (hk : k ≤ m)
    (f : fullSlice m k → ℝ) :
    (𝔼 e, 𝔼 X : BlockRows m k b hb, f (relabeledBlockRow e X)) = 𝔼 X, f X := by
  classical
  let u (X : Finset (Fin m)) := if h : X ∈ (univ : Finset (Fin m)).powersetCard k then f ⟨X,h⟩ else 0
  have hu (X : fullSlice m k) : u X.val = f X := by
    unfold u
    exact dif_pos X.property
  calc
    _ = 𝔼 e : Equiv.Perm (Fin m), 𝔼 X : BlockRows m k b hb,
        u ((assembleBlockRow X).val.map e.toEmbedding) := by
      apply Fintype.expect_equiv (Equiv.inv (Equiv.Perm (Fin m)))
      intro e
      exact expect_congr rfl fun X _ => (hu (relabeledBlockRow e X)).symm
    _ = 𝔼 Y ∈ (univ : Finset (Fin m)).powersetCard k, u Y :=
      balanced_block_marginal hb hk u
    _ = _ := (expect_subtype_finset _ u).symm.trans
      (expect_congr rfl fun X _ => hu X)

noncomputable def sliceProjectionWeight (m k b : ℕ) (hb : 0 < b) : ℝ :=
  (Fintype.card (fullSlice m k) : ℝ) /
    ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) * Fintype.card (BlockRows m k b hb))

noncomputable def sliceProjectionAverage {m k b : ℕ} (hb : 0 < b) :
    SliceSpace m k →ₗ[ℝ] SliceSpace m k :=
  blockProjectionAverage (fun _ => sliceProjectionWeight m k b hb)
    (relabeledSliceRestriction hb) (fun _ => conditionalSliceSpace hb)

theorem balanced_slice_scalar {m k b : ℕ} (hb : 0 < b) :
    ∃ ρ : ℝ, ∀ f ∈ L (univ : Finset (Fin m)) k b, sliceProjectionAverage hb f = ρ • f := by
  let R : SliceSpace m k →ₗ[ℝ] EuclideanSpace ℝ (BlockRows m k b hb) :=
    { toFun := fun f => WithLp.toLp 2 fun X => f (assembleBlockRow X)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨c,hc⟩ := slice_block_projection_scalar R (conditionalSliceSpace hb)
    (sliceProjectionWeight m k b hb)
  exact ⟨c b,hc b⟩

theorem expect_euclidean_sq {X : Type*} [Fintype X] (f : EuclideanSpace ℝ X) :
    (𝔼 x, (f x)^2) = ‖f‖^2 / Fintype.card X := by
  rw [expect_eq_sum_div_card,card_univ,EuclideanSpace.real_norm_sq_eq]

theorem balanced_conditional_energy {m k b : ℕ} (hb : 0 < b)
    (hlarge : 20*b ≤ k) (hhalf : k+k ≤ m) (g : SliceSpace m k)
    (hg : g ∈ L (univ : Finset (Fin m)) k b) (e : Equiv.Perm (Fin m)) :
    (𝔼 X, ((conditionalSliceSpace hb).starProjection (relabeledSliceRestriction hb e g) X)^2)
      ≤ (16 : ℝ)^b * (𝔼 X, (g X)^2) := by
  classical
  let v := slicePull e⁻¹ g
  have hv : v ∈ L (univ : Finset (Fin m)) k b := slice_degree_invariant _ hg
  have hk : k ≤ m := by omega
  have hj : b ≤ min k (m-k) := by omega
  obtain ⟨a,ha,haval⟩ := slice_harmonic_array (I := (univ : Finset (Fin m)))
    (by simpa using hk) (by simpa using hj) (mem_level hv)
  let f (X : Finset (Fin m)) := ∑ J ∈ X.powersetCard b, a J
  have he (X : fullSlice m k) : v X = f X.val :=
    ((ext_apply v X.property).symm).trans (haval _ X.property)
  have hmean : smean (univ : Finset (Fin m)) k (fun U => (f U)^2) = 𝔼 X, (g X)^2 := by
    rw [smean,← expect_subtype_finset]
    refine (expect_congr rfl (fun X _ => congrArg (fun z : ℝ => z^2) (he X).symm)).trans ?_
    exact Fintype.expect_equiv (slicePerm e⁻¹) _ _ (fun _ => rfl)
  rw [conditional_slice_projection]
  refine (le_of_eq (expect_congr rfl fun X _ => ?_)).trans
    ((balanced_harmonic_projection_energy hb hlarge hhalf a ha).trans_eq (by rw [hmean]))
  dsimp only
  congr 1
  change (∑ Y, tensorKernel (balancedProjectionKernel hb) X Y *
    v (assembleBlockRow Y)) = _
  simp_rw [he]
  rfl

end WindowSlices
