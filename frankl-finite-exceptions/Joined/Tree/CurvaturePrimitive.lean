module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Joined.Tree.GaussianDerivative
public import Joined.Tree.GaussianInverse

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BoundedContinuousFunction Interval

namespace WindowTree

/-- The primitive with value zero at the origin. -/
noncomputable def originPrimitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in 0..x, f y

theorem originPrimitive_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (originPrimitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem originPrimitive_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (originPrimitive f) :=
  continuous_iff_continuousAt.mpr fun x => (originPrimitive_hasDerivAt f hf x).continuousAt

theorem originPrimitive_even_to_odd (f : ℝ → ℝ) (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    originPrimitive f (-x) = -originPrimitive f x := by
  unfold originPrimitive
  calc
    _ = ∫ y in 0..(-x), f (-y) := by simp only [hf]
    _ = _ := by rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]

theorem originPrimitive_odd_to_even (f : ℝ → ℝ) (hf : ∀ x, f (-x) = -f x) (x : ℝ) :
    originPrimitive f (-x) = originPrimitive f x := by
  unfold originPrimitive
  have h := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := -x)
  rw [neg_neg, neg_zero] at h
  simp only [hf, intervalIntegral.integral_neg] at h
  have hs : (∫ y in x..0, f y) = -(∫ y in 0..x, f y) :=
    intervalIntegral.integral_symm 0 x
  exact neg_inj.mp (h.trans hs)

theorem originPrimitive_bound (f : ℝ →ᵇ ℝ) (x : ℝ) :
    ‖originPrimitive f x‖ ≤ ‖f‖ * ‖x‖ := by
  unfold originPrimitive
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := x) (fun y _ => f.norm_coe_le_norm y)

theorem secondPrimitive_bound (f : ℝ →ᵇ ℝ) (x : ℝ) :
    ‖originPrimitive (originPrimitive f) x‖ ≤ ‖f‖ * x^2 := by
  unfold originPrimitive
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := originPrimitive f) (a := 0) (b := x) (C := ‖f‖ * ‖x‖) ?_
  · rw [sub_zero, Real.norm_eq_abs x, mul_assoc, ← sq, sq_abs] at h
    exact h
  · intro t ht
    refine (originPrimitive_bound f t).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simp only [Real.norm_eq_abs]
    by_cases h : 0 ≤ x
    · rw [Set.uIoc_of_le h] at ht
      rw [abs_of_nonneg ht.1.le, abs_of_nonneg h]
      exact ht.2
    · have h' : x ≤ 0 := (not_le.mp h).le
      rw [Set.uIoc_of_ge h'] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos h']
      linarith [ht.1]

theorem gaussian_integrable_quadratic (m C : ℝ) (v : ℝ≥0) (f : ℝ → ℝ)
    (hf : Measurable f) (hbound : ∀ y, ‖f y‖ ≤ C*(1+y^2)) :
    Integrable f (gaussianReal m v) := by
  have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) := by
    exact_mod_cast memLp_id_gaussianReal (μ := m) (v := v) 2
  have hb : Integrable (fun y : ℝ => C*(1+y^2)) (gaussianReal m v) :=
    ((integrable_const 1).add h.integrable_sq).const_mul C
  exact Integrable.mono' hb hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-- Recover an even function from its even bounded continuous second
derivative, fixing the integration constant by Gaussian centering. -/
noncomputable def gaussianCenteredPrimitive (v : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  originPrimitive (originPrimitive f) x - ∫ y, originPrimitive (originPrimitive f) y ∂gaussianReal 0 v

theorem gaussianCenteredPrimitive_deriv (v : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    HasDerivAt (gaussianCenteredPrimitive v f) (originPrimitive f x) x :=
  (originPrimitive_hasDerivAt _ (originPrimitive_continuous f f.continuous) x).sub_const _

theorem gaussianCenteredPrimitive_even (v : ℝ≥0) (f : ℝ →ᵇ ℝ)
    (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    gaussianCenteredPrimitive v f (-x) = gaussianCenteredPrimitive v f x := by
  unfold gaussianCenteredPrimitive
  rw [originPrimitive_odd_to_even _ (originPrimitive_even_to_odd f hf)]

theorem gaussianCenteredPrimitive_growth (v : ℝ≥0) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    ‖gaussianCenteredPrimitive v f x‖ ≤ ‖f‖ * (x^2 + v) := by
  let g := originPrimitive (originPrimitive f)
  have h2 : Integrable (fun y : ℝ => y^2) (gaussianReal 0 v) := by
    have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := by
      exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := v) 2
    exact h.integrable_sq
  have hμ : ‖∫ y, g y ∂gaussianReal 0 v‖ ≤ ‖f‖*(v : ℝ) := calc
    _ ≤ ∫ y, ‖f‖ * y^2 ∂gaussianReal 0 v :=
      norm_integral_le_of_norm_le (h2.const_mul _) (Filter.Eventually.of_forall (secondPrimitive_bound f))
    _ = _ := by
      rw [integral_const_mul]
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hv
      simp only [integral_id_gaussianReal, sub_zero] at hv
      rw [hv]
  change ‖g x - ∫ y, g y ∂gaussianReal 0 v‖ ≤ _
  rw [mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (secondPrimitive_bound f x) hμ)

/-- Affine evaluation preserves integrability under Gaussian noise for
a continuous function with at most quadratic growth. -/
theorem gaussian_integrable_affine_quadratic (m c C : ℝ) (v : ℝ≥0) (f : ℝ → ℝ)
    (hf : Measurable f) (hC : 0 ≤ C) (hbound : ∀ y, ‖f y‖ ≤ C*(1+y^2)) :
    Integrable (fun y => f (c+y)) (gaussianReal m v) := by
  let B := C*(3+2*c^2)
  apply gaussian_integrable_quadratic m B v _ (hf.comp (by fun_prop))
  intro y
  dsimp [B]
  rw [mul_assoc]
  refine (hbound _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h := sq_nonneg (c-y)
  have h' := mul_nonneg (sq_nonneg c) (sq_nonneg y)
  nlinarith only [h,h',sq_nonneg c,sq_nonneg y]

/-- Subtracting the Gaussian mean centres the reconstructed even
primitive. -/
theorem gaussianCenteredPrimitive_mean (v : ℝ≥0) (f : ℝ →ᵇ ℝ) :
    ∫ x, gaussianCenteredPrimitive v f x ∂gaussianReal 0 v = 0 := by
  have hg := originPrimitive_continuous _ (originPrimitive_continuous f f.continuous)
  have hi := gaussian_integrable_quadratic 0 ‖f‖ v _ hg.measurable (fun x =>
    (secondPrimitive_bound f x).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))
  unfold gaussianCenteredPrimitive
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

end WindowTree
