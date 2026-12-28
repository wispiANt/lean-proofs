module

public import Joined.InteriorTensorProjection

@[expose] public section

open Finset
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {I : Type*} [DecidableEq I] [Fintype I]
variable {A B : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- If each feature covariance is a scalar times a projection kernel, the
tensor feature array costs at most the product of those scalars in mean square. -/
theorem tensor_feature_energy_many
    (μ : ∀ i, A i → ℝ) (φ : ∀ i, A i → B i → ℝ)
    (K : ∀ i, B i → B i → ℝ)
    (hsym : ∀ i (x y : B i), K i x y = K i y x)
    (hidem : ∀ i (x z : B i), (∑ y, K i x y * K i y z) = K i x z)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i u v, (∑ x, μ i x * (φ i x u * φ i x v)) =
      c i * K i u v)
    (coeff : (∀ i, B i) → ℝ) :
    (∑ x : ∀ i, A i, (∏ i, μ i (x i)) *
      (∑ u : ∀ i, B i, coeff u * ∏ i, φ i (x i) (u i))^2) ≤
      (∏ i, c i) * ∑ u, (coeff u)^2 := by
  let W (x : ∀ i, A i) := ∏ i, μ i (x i)
  let F (x : ∀ i, A i) (u : ∀ i, B i) := ∏ i, φ i (x i) (u i)
  let v : EuclideanSpace ℝ (∀ i, B i) := WithLp.toLp 2 coeff
  let P := finiteKernelMap (tensorKernel K)
  let S := LinearMap.range P
  have hP : P v = S.starProjection v :=
    tensor_kernel_is_projection K hsym hidem v
  have hgram (u z : ∀ i, B i) :
      (∑ x, W x * (F x u * F x z)) = (∏ i, c i) * tensorKernel K u z := by
    change (∑ x : ∀ i, A i, (∏ i, μ i (x i)) * ((∏ i, φ i (x i) (u i)) *
      (∏ i, φ i (x i) (z i)))) = _
    calc
      _ = ∑ x : ∀ i, A i, ∏ i, μ i (x i) * (φ i (x i) (u i) * φ i (x i) (z i)) :=
        sum_congr rfl fun x _ => by rw [prod_mul_distrib,prod_mul_distrib]
      _ = ∏ i, ∑ x : A i, μ i x * (φ i x (u i) * φ i x (z i)) :=
        (Fintype.prod_sum (fun i x => μ i x * (φ i x (u i) * φ i x (z i)))).symm
      _ = _ := by simp only [h,prod_mul_distrib,tensorKernel]
  have hS : ⟪v,P v⟫_ℝ ≤ ∑ u, (coeff u)^2 := by
    rw [hP, ← Submodule.inner_starProjection_left_eq_right]
    change RCLike.re (⟪S.starProjection v,v⟫_ℝ) ≤ _
    rw [Submodule.re_inner_starProjection_eq_normSq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (S.norm_starProjection_apply_le v) 2).trans_eq
      (EuclideanSpace.real_norm_sq_eq v)
  have hinner : ⟪v,P v⟫_ℝ = ∑ u, ∑ z, (coeff u * coeff z) * tensorKernel K u z := by
    rw [PiLp.inner_apply]
    change (∑ u, (∑ z, tensorKernel K u z * coeff z) * coeff u) = _
    simp_rw [sum_mul]
    exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => by ring
  change (∑ x, W x * (∑ u, coeff u * F x u)^2) ≤ _
  calc
    _ = ∑ u, ∑ z, (coeff u * coeff z) * ∑ x, W x * (F x u * F x z) := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
    _ = (∏ i, c i) * ⟪v,P v⟫_ℝ := by
      simp only [hgram,hinner,mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun z _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS (prod_nonneg fun i _ => hc i)

end WindowSlices
