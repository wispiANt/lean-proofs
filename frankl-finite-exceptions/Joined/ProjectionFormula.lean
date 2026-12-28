module

public import Joined.ProjectionResidual

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

universe u

variable {α : Type u} [decAlpha : DecidableEq α]

private theorem constant_mem {I : Finset α} {k : ℕ} {j : ℕ} (hj : 0 < j) (a : ℝ) :
    res I k (fun _ => a) ∈ V I k j := by
  have he : res I k (fun _ => a) = a • res I k (sub ∅) := by
    rw [← map_smul]
    congr 1
    funext X
    simp [sub]
  rw [he]
  exact Submodule.smul_mem _ _ (sub_mem (empty_subset I) (by simpa using hj))

/-- Projection onto constants on a nonempty slice. -/
theorem slice_constant_projection {I : Finset α} {k : ℕ} (hk : k ≤ I.card)
    (f : Finset α → ℝ) :
    (V I k 1).starProjection (res I k f) = res I k (fun _ => smean I k f) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (constant_mem (by decide) _)
  rw [← map_sub]
  apply (Submodule.mem_orthogonal _ _).2
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨J,hJ,rfl⟩ := hz
    have he : J = ∅ := card_eq_zero.mp (by have := hJ.2; omega)
    subst J
    rw [inner_res]
    have hmean : smean I k (fun X => f X - smean I k f) = 0 := by
      rw [smean_sub,smean_const hk,sub_self]
    rw [smean_eq] at hmean
    simpa [sub] using (div_eq_zero_iff.mp hmean).resolve_right
      (by exact_mod_cast (Nat.choose_pos hk).ne')
  | zero => simp
  | add x y _ _ hx hy => simp only [inner_add_left,hx,hy,zero_add]
  | smul a x _ hx => simp only [inner_smul_left,hx,mul_zero]

/-- The projection onto degrees zero and one is the mean plus the centered linear score. -/
theorem slice_affine_projection {I : Finset α} {k : ℕ}
    (hk : 0 < k) (hkI : k < I.card) (f : Finset α → ℝ) :
    (V I k 2).starProjection (res I k f) =
      res I k (fun X => smean I k f + ∑ i ∈ X, bitCoeff I k f i) := by
  classical
  let γ := smean I k f
  let c := bitCoeff I k f
  let w (X : Finset α) := γ + ∑ i ∈ X, c i
  have hw : res I k w ∈ V I k 2 := by
    have he :
        res I k w = res I k (fun _ => γ) + ∑ i ∈ I, c i • res I k (sub {i}) := by
      simp_rw [← map_smul]
      rw [← map_sum, ← map_add]
      apply res_congr
      intro X hX
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change γ + (∑ i ∈ X, c i) = γ + ∑ i ∈ I, c i * sub {i} X
      simp only [sub, singleton_subset_iff, mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      have hfilter : I.filter (· ∈ X) = X := by
        ext i
        exact ⟨fun h => (mem_filter.mp h).2,
          fun h => mem_filter.mpr ⟨(mem_powersetCard.mp hX).1 h,h⟩⟩
      rw [hfilter]
    rw [he]
    exact Submodule.add_mem _ (constant_mem (by decide) γ)
      (Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (sub_mem (singleton_subset_iff.mpr hi) (by simp)))
  have hr : res I k f - res I k w ∈ (V I k 2)ᗮ := by
    rw [← map_sub]
    have he : f - w = projectionResidual I k f := by
      funext X
      change f X - (γ + ∑ i ∈ X, c i) = f X - γ - ∑ i ∈ X, c i
      ring
    rw [he]
    exact residual_orthogonal hk hkI f
  exact Submodule.eq_starProjection_of_mem_orthogonal hw hr

/-- The degree-one projection is the centered sum of the link-difference coefficients. -/
theorem slice_linear_projection {I : Finset α} {k : ℕ}
    (hk : 0 < k) (hkI : k < I.card) (f : Finset α → ℝ) :
    pr I k 1 (res I k f) = res I k (fun X => ∑ i ∈ X, bitCoeff I k f i) := by
  rw [pr_apply]
  change (V I k 2).starProjection (res I k f) - (V I k 1).starProjection (res I k f) = _
  rw [slice_affine_projection hk hkI, slice_constant_projection hkI.le, ← map_sub]
  congr 1
  funext X
  change smean I k f + (∑ i ∈ X, bitCoeff I k f i) - smean I k f = _
  ring

end WindowSlices
