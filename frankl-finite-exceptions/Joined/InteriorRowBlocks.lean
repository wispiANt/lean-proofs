module

public import Joined.InteriorPiBlocks
public import Joined.InteriorSliceProjection
public import Joined.InteriorTensorProjection

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators

namespace WindowSlices

theorem expect_subtype_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (𝔼 x : s, f x.val) = 𝔼 x ∈ s, f x := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, Fintype.card_coe]
  exact congrArg (fun t : ℝ => t / s.card) (Finset.sum_coe_sort s f)

namespace InteriorBlock

/-- A centered linear slice regarded as a finite type of admissible rows. -/
def sliceRows {α : Type*} [DecidableEq α] (I : Finset α) (k : ℕ) :
    InteriorBlock (I.powersetCard k) where
  rows := univ
  near X Y := (X.val \ Y.val).card ≤ 1
  score g := WithLp.toLp 2 g ∈ L I k 1

theorem sliceRows_hasEstimate {α : Type*} [DecidableEq α] {I : Finset α} {k : ℕ}
    (hk : 0 < k) (hkI : k < I.card) (hfrac : (k : ℝ) / I.card ≤ 3/5) :
    (sliceRows I k).HasEstimate 50 (1/4) := by
  classical
  intro D g hg
  let z : E I k := WithLp.toLp 2 g
  let c := bitCoeff I k (ext I k z)
  let f (X : Finset α) := ∑ i ∈ X, c i
  let D' (X : Finset α) := ∃ h : X ∈ I.powersetCard k, D ⟨X,h⟩
  have hcz : ∑ i ∈ I, c i = 0 := by
    simp only [c,bitCoeff, ← mul_sum, bit_difference_centred hk hkI, mul_zero]
  have hf : res I k f = z := by
    rw [← slice_linear_projection hk hkI (ext I k z),res_ext,pr_of_mem hg,ite_eq_left rfl]
  have hval (X : I.powersetCard k) : f X.val = g X :=
    congrArg (fun z : E I k => z X) hf
  have hD (X : I.powersetCard k) : D' X.val ↔ D X := by
    constructor
    · rintro ⟨h,hh⟩
      exact hh
    · exact fun h => ⟨X.property,h⟩
  have hi (X : I.powersetCard k) :
      (slice I k).inside D' X.val ↔ (sliceRows I k).inside D X := by
    constructor
    · intro h Y hy hr
      exact (hD Y).mp (h Y.val Y.property hr)
    · intro h Y hy hr
      exact ⟨hy,h ⟨Y,hy⟩ (mem_univ _) hr⟩
  have hm : (slice I k).mass D' = (sliceRows I k).mass D := by
    let u (X : Finset α) : ℝ := @ite ℝ (D' X) (Classical.propDecidable _) 1 0
    change (𝔼 X ∈ I.powersetCard k, u X) = 𝔼 X : I.powersetCard k, if D X then (1:ℝ) else 0
    refine (expect_subtype_finset _ u).symm.trans ?_
    exact expect_congr rfl fun X _ => by simp [u,hD]
  have he : (slice I k).energy D' f = (sliceRows I k).energy D g := by
    refine (expect_subtype_finset (I.powersetCard k)
      (fun X => if (slice I k).inside D' X then f X^2 else 0)).symm.trans ?_
    exact expect_congr rfl fun X _ => by simp [hi,hval]
  have hsq : (𝔼 X ∈ (slice I k).rows, f X ^ 2) = 𝔼 X ∈ (sliceRows I k).rows, g X ^ 2 := by
    refine (expect_subtype_finset (I.powersetCard k) (fun X => f X^2)).symm.trans ?_
    exact expect_congr rfl fun X _ => by rw [hval]
  have h := slice_hasEstimate hk hkI hfrac D' f ⟨c,hcz,fun _ => rfl⟩
  rwa [he,hm,hsq] at h

end InteriorBlock

/-- Every section of a tensor projection lies in its respective local space. -/
theorem tensor_range_sections {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ i, Fintype (X i)]
    (H : ∀ i, Submodule ℝ (EuclideanSpace ℝ (X i)))
    (g : EuclideanSpace ℝ (∀ i, X i)) (i : J) (x : ∀ i, X i) :
    WithLp.toLp 2 (fun a => finiteKernelMap
        (tensorKernel fun j => operatorKernel (H j).starProjection.toLinearMap)
        g (Function.update x i a)) ∈ H i := by
  classical
  let K (j : J) := operatorKernel (H j).starProjection.toLinearMap
  let w (y : ∀ j, X j) := (∏ j ∈ univ.erase i, K j (x j) (y j)) * g y
  let v (y : ∀ j, X j) := (H i).starProjection (EuclideanSpace.basisFun (X i) ℝ (y i))
  have h :
      WithLp.toLp 2 (fun a => finiteKernelMap
        (tensorKernel fun j => operatorKernel (H j).starProjection.toLinearMap)
        g (Function.update x i a)) = ∑ y, w y • v y := by
    ext a
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ y, tensorKernel K (Function.update x i a) y * g y) = ∑ y, w y * v y a
    refine sum_congr rfl fun y _ => ?_
    have hK : tensorKernel K (Function.update x i a) y =
        (∏ j ∈ univ.erase i, K j (x j) (y j)) * K i a (y i) := by
      unfold tensorKernel
      rw [← prod_erase_mul _ _ (mem_univ i),Function.update_self]
      congr 1
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [hK]
    change _ = ((∏ j ∈ univ.erase i, K j (x j) (y j)) * g y) * K i a (y i)
    ring
  rw [h]
  exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ((H i).starProjection_apply_mem _)

end WindowSlices
