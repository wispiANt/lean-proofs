module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Joined.BridgeDirections

@[expose] public section

/-! The uniform direction law for the random section of Theorem 4.1. -/

open Set MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace Diffuse

def sphereNormalize {N : ℕ} (x : Vec N) : Vec N := ‖x‖⁻¹ • x

theorem sphereNormalize_measurable (N : ℕ) : Measurable (sphereNormalize : Vec N → Vec N) := by
  unfold sphereNormalize
  fun_prop

def priceSphereLaw (N : ℕ) : Measure (Vec N) :=
  (stdGaussian (Vec N)).map sphereNormalize

instance (N : ℕ) : IsProbabilityMeasure (priceSphereLaw N) :=
  by unfold priceSphereLaw; infer_instance

/-- The normalized Gaussian direction law is invariant under every
orthogonal change of coordinates. -/
theorem priceSphereLaw_invariant {N : ℕ} (e : Vec N ≃ₗᵢ[ℝ] Vec N) :
    MeasurePreserving e (priceSphereLaw N) (priceSphereLaw N) := by
  refine ⟨e.continuous.measurable, ?_⟩
  change ((stdGaussian (Vec N)).map sphereNormalize).map e = _
  rw [Measure.map_map e.continuous.measurable (sphereNormalize_measurable N),
    show (e : Vec N → Vec N) ∘ sphereNormalize = sphereNormalize ∘ e by
      funext x
      simp [sphereNormalize],
    ← Measure.map_map (sphereNormalize_measurable N) e.continuous.measurable,
    stdGaussian_map]
  rfl

/-- In positive dimension, Gaussian directions lie on the unit sphere
with probability one. -/
theorem priceSphereLaw_ae_unit {N : ℕ} (hN : 0 < N) :
    ∀ᵐ x ∂priceSphereLaw N, ‖x‖ = 1 := by
  let i : Fin N := ⟨0, hN⟩
  let e : Vec N := EuclideanSpace.single i 1
  have hmap := bridgeDirection_gaussian e (by simp [e])
  have hzero : ∀ᵐ x ∂stdGaussian (Vec N), x ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have hpre : (stdGaussian (Vec N)) ((fun x => inner ℝ e x) ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply hmap.measurable (measurableSet_singleton 0), hmap.map_eq]
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton 0
    exact measure_mono_null (fun x hx => by
      change x = 0 at hx
      simp [hx]) hpre
  apply (ae_map_iff (sphereNormalize_measurable N).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  filter_upwards [hzero] with x hx
  exact norm_smul_inv_norm hx

/-- Each coordinate of the sphere law has second moment `1/N`. -/
theorem priceSphereLaw_coordinate_second {N : ℕ} (i : Fin N) :
    (∫ x : Vec N, (x i) ^ 2 ∂priceSphereLaw N) = 1 / N := by
  let σ := priceSphereLaw N
  have hN : 0 < N := (Nat.zero_le i.val).trans_lt i.isLt
  have hunit := priceSphereLaw_ae_unit hN
  have hint (j : Fin N) : Integrable (fun x : Vec N => (x j) ^ 2) σ := by
    apply (memLp_top_of_bound (by fun_prop) 1 ?_).integrable le_top
    filter_upwards [hunit] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
    have hj : |x j| ≤ 1 := by simpa [Real.norm_eq_abs, hx] using hnorm
    nlinarith [sq_abs (x j), abs_nonneg (x j)]
  have hsame (j : Fin N) :
      (∫ x : Vec N, (x j) ^ 2 ∂σ) = ∫ x : Vec N, (x i) ^ 2 ∂σ := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
    have hmap := priceSphereLaw_invariant e
    have h := hmap.integral_comp e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      (fun x : Vec N => (x i) ^ 2)
    simpa [e, LinearIsometryEquiv.piLpCongrLeft_apply] using h
  have hsum : (∫ x : Vec N, ∑ j, (x j)^2 ∂σ) = 1 := by
    rw [← show (∫ _x : Vec N, (1 : ℝ) ∂σ) = 1 by simp]
    apply integral_congr_ae
    filter_upwards [hunit] with x hx
    rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  rw [integral_finsetSum _ (fun j _ => hint j)] at hsum
  simp only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (eq_div_iff (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)).mpr (by rwa [mul_comm])

end Diffuse
