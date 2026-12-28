module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {I : Type*} [DecidableEq I] [Fintype I]
variable {A : I → Type*} [∀ i, Fintype (A i)]

/-- The kernel of the product of the per-block projections. -/
noncomputable def tensorKernel (K : ∀ i, A i → A i → ℝ)
    (x y : ∀ i, A i) : ℝ := ∏ i, K i (x i) (y i)

theorem tensor_kernel_product_score (K : ∀ i, A i → A i → ℝ)
    (f : ∀ i, A i → ℝ) (x : ∀ i, A i) :
    (∑ y : ∀ i, A i, tensorKernel K x y * ∏ i, f i (y i)) =
      ∏ i, ∑ y : A i, K i (x i) y * f i y := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun y _ => by rw [tensorKernel,prod_mul_distrib]

theorem tensor_kernel_idempotent (K : ∀ i, A i → A i → ℝ)
    (hK : ∀ i (x z : A i), (∑ y, K i x y * K i y z) = K i x z)
    (x z : ∀ i, A i) :
    (∑ y, tensorKernel K x y * tensorKernel K y z) = tensorKernel K x z := by
  calc
    _ = ∏ i, ∑ y : A i, K i (x i) y * K i y (z i) :=
      tensor_kernel_product_score K (fun i y => K i y (z i)) x
    _ = _ := by simp only [hK,tensorKernel]

theorem tensor_kernel_symmetric (K : ∀ i, A i → A i → ℝ)
    (hK : ∀ i (x y : A i), K i x y = K i y x)
    (x y : ∀ i, A i) : tensorKernel K x y = tensorKernel K y x := by
  exact prod_congr rfl fun i _ => hK i _ _

/-- A symmetric idempotent matrix acts as the orthogonal projection onto
its range. The finite block tensor projection uses this form. -/
noncomputable def finiteKernelMap {Ω : Type*} [Fintype Ω] (K : Ω → Ω → ℝ) :
    EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω where
  toFun f := WithLp.toLp 2 fun x => ∑ y, K x y * f y
  map_add' f g := by
    ext x
    change (∑ y, K x y * (f y + g y)) = ∑ y, K x y * f y + ∑ y, K x y * g y
    simp only [mul_add,sum_add_distrib]
  map_smul' a f := by
    ext x
    change (∑ y, K x y * (a * f y)) = a * ∑ y, K x y * f y
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring

theorem kernel_map_selfAdjoint {Ω : Type*} [Fintype Ω] (K : Ω → Ω → ℝ)
    (hK : ∀ x y, K x y = K y x) (f g : EuclideanSpace ℝ Ω) :
    ⟪finiteKernelMap K f,g⟫_ℝ = ⟪f,finiteKernelMap K g⟫_ℝ := by
  simp only [PiLp.inner_apply]
  change (∑ x, g x * ∑ y, K x y * f y) = ∑ y, (∑ x, K y x * g x) * f y
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [hK x y]; ring

theorem kernel_map_idempotent {Ω : Type*} [Fintype Ω] (K : Ω → Ω → ℝ)
    (hK : ∀ x z, (∑ y, K x y * K y z) = K x z) (f : EuclideanSpace ℝ Ω) :
    finiteKernelMap K (finiteKernelMap K f) = finiteKernelMap K f := by
  ext x
  change (∑ y, K x y * ∑ z, K y z * f z) = ∑ z, K x z * f z
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by rw [← sum_mul,hK]

theorem kernel_map_is_projection {Ω : Type*} [Fintype Ω] (K : Ω → Ω → ℝ)
    (hsym : ∀ x y, K x y = K y x)
    (hidem : ∀ x z, (∑ y, K x y * K y z) = K x z) (f : EuclideanSpace ℝ Ω) :
    finiteKernelMap K f = (LinearMap.range (finiteKernelMap K)).starProjection f := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := LinearMap.range (finiteKernelMap K)) (u := f) (v := finiteKernelMap K f) ⟨f,rfl⟩ ?_
  rintro _ ⟨g,rfl⟩
  rw [inner_sub_left,← kernel_map_selfAdjoint K hsym f g]
  rw [← kernel_map_selfAdjoint K hsym (finiteKernelMap K f) g,
    kernel_map_idempotent K hidem]
  exact sub_self _

/-- Matrix entries of a linear map on a finite Euclidean space. -/
noncomputable def operatorKernel {Ω : Type*} [Fintype Ω]
    (L : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω) (x y : Ω) : ℝ :=
  L (EuclideanSpace.basisFun Ω ℝ y) x

theorem finite_kernel_map_operator {Ω : Type*} [Fintype Ω]
    (L : EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω) (f : EuclideanSpace ℝ Ω) :
    finiteKernelMap (operatorKernel L) f = L f := by
  classical
  let b := EuclideanSpace.basisFun Ω ℝ
  have hf : (∑ y, f y • b y) = f := by
    simpa only [b,EuclideanSpace.basisFun_repr] using b.sum_repr f
  ext x
  change (∑ y, L (b y) x * f y) = L f x
  conv_rhs => rw [← hf,map_sum]
  change (∑ y, L (b y) x * f y) = ((∑ y, L (f y • b y)).ofLp) x
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  exact sum_congr rfl fun y _ => by rw [map_smul]; exact mul_comm _ _

theorem starProjection_kernel_symmetric {Ω : Type*} [Fintype Ω]
    (H : Submodule ℝ (EuclideanSpace ℝ Ω)) (x y : Ω) :
    operatorKernel H.starProjection.toLinearMap x y =
      operatorKernel H.starProjection.toLinearMap y x := by
  classical
  let b := EuclideanSpace.basisFun Ω ℝ
  have he (f : EuclideanSpace ℝ Ω) (z : Ω) : ⟪b z, f⟫_ℝ = f z := by
    simpa [b] using ((EuclideanSpace.basisFun Ω ℝ).repr_apply_apply f z).symm
  change H.starProjection (b y) x = H.starProjection (b x) y
  rw [← he,← he,← Submodule.inner_starProjection_left_eq_right,real_inner_comm]

theorem starProjection_kernel_idempotent {Ω : Type*} [Fintype Ω]
    (H : Submodule ℝ (EuclideanSpace ℝ Ω)) (x z : Ω) :
    (∑ y, operatorKernel H.starProjection.toLinearMap x y *
      operatorKernel H.starProjection.toLinearMap y z) =
      operatorKernel H.starProjection.toLinearMap x z := by
  let b := EuclideanSpace.basisFun Ω ℝ
  change (finiteKernelMap (operatorKernel H.starProjection.toLinearMap)
    (H.starProjection (b z))) x = H.starProjection (b z) x
  rw [finite_kernel_map_operator]
  exact congrArg (fun v : EuclideanSpace ℝ Ω => v x) (Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem H _))

/-- Tensor block kernels give conditional orthogonal projections. -/
theorem tensor_kernel_is_projection (K : ∀ i, A i → A i → ℝ)
    (hsym : ∀ i (x y : A i), K i x y = K i y x)
    (hidem : ∀ i (x z : A i), (∑ y, K i x y * K i y z) = K i x z)
    (f : EuclideanSpace ℝ (∀ i, A i)) :
    finiteKernelMap (tensorKernel K) f =
      (LinearMap.range (finiteKernelMap (tensorKernel K))).starProjection f :=
  kernel_map_is_projection _ (tensor_kernel_symmetric K hsym) (tensor_kernel_idempotent K hidem) f

end WindowSlices
