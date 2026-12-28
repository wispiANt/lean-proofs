module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Joined.Tree.CurvatureWeights
public import Joined.Tree.GaussianCurvature

@[expose] public section

open Filter MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped NNReal Topology BoundedContinuousFunction

namespace WindowTree

theorem gaussianCurvatureAverage_norm_le (v : ℝ≥0) (t : ℝ)
    (f : ℝ →ᵇ ℝ) (x : ℝ) : ‖gaussianCurvatureAverage v t f x‖ ≤ ‖f‖ := by
  unfold gaussianCurvatureAverage
  have h := norm_integral_le_of_norm_le_const
    (μ := gaussianReal 0 ((1-t^2).toNNReal*v)) (f := fun y => f (t*x+y)) (C := ‖f‖)
    (Eventually.of_forall fun y => f.norm_coe_le_norm (t*x+y))
  rwa [probReal_univ, mul_one] at h

theorem gaussianCurvatureAverage_continuous (v : ℝ≥0) (t : ℝ)
    (f : ℝ →ᵇ ℝ) : Continuous (gaussianCurvatureAverage v t f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold ContinuousAt gaussianCurvatureAverage
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact Eventually.of_forall (fun s =>
      (f.continuous.comp (show Continuous (fun y : ℝ => t*s+y) by fun_prop)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun s => Eventually.of_forall (fun y => f.norm_coe_le_norm (t*s+y)))
  · exact integrable_const _
  · exact Eventually.of_forall (fun y => (f.continuous.comp
      (show Continuous (fun s : ℝ => t*s+y) by fun_prop)).continuousAt)

noncomputable def gaussianCurvatureBounded (v : ℝ≥0) (t : ℝ) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_,gaussianCurvatureAverage_continuous v t f⟩ (2*‖f‖)
    (dist_le_two_norm' (gaussianCurvatureAverage_norm_le v t f))

/-- Gaussian averaging acts on bounded continuous functions with
operator norm at most one. -/
noncomputable def gaussianCurvatureOp (v : ℝ≥0) (t : ℝ) :
    (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) := by
  let L : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ) :=
    { toFun := gaussianCurvatureBounded v t
      map_add' := by
        intro f g
        ext x
        change gaussianCurvatureAverage v t (⇑(f+g)) x =
          gaussianCurvatureAverage v t f x + gaussianCurvatureAverage v t g x
        unfold gaussianCurvatureAverage
        rw [show (fun y : ℝ => (f+g) (t*x+y)) =
          (fun y => f (t*x+y) + g (t*x+y)) from rfl, integral_add]
        · exact Integrable.of_bound (f.continuous.comp (by fun_prop)).aestronglyMeasurable _
            (Eventually.of_forall fun y => f.norm_coe_le_norm (t*x+y))
        · exact Integrable.of_bound (g.continuous.comp (by fun_prop)).aestronglyMeasurable _
            (Eventually.of_forall fun y => g.norm_coe_le_norm (t*x+y))
      map_smul' := by
        intro c f
        ext x
        change gaussianCurvatureAverage v t (⇑(c • f)) x = c * gaussianCurvatureAverage v t f x
        unfold gaussianCurvatureAverage
        exact integral_const_mul _ _ }
  exact L.mkContinuous 1 (fun f => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
      (fun x => gaussianCurvatureAverage_norm_le v t f x))

theorem gaussianCurvatureOp_apply (v : ℝ≥0) (t : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    gaussianCurvatureOp v t f x = gaussianCurvatureAverage v t f x := rfl

theorem gaussianCurvatureOp_norm (v : ℝ≥0) (t : ℝ) : ‖gaussianCurvatureOp v t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    (fun x => gaussianCurvatureAverage_norm_le v t f x)

noncomputable def curvatureDerivativeOp (v : ℝ≥0) (a : ℝ) (i : ℕ) :
    (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (2*((1-a)/2)^i) • gaussianCurvatureOp v ((1-a)/2) - a^i • gaussianCurvatureOp v (-a)

private theorem curvatureDerivativeOp_norm (v : ℝ≥0) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (i : ℕ) (hi : 2 ≤ i) :
    ‖curvatureDerivativeOp v a i‖ ≤ 1/2 := by
  have hb : 0 ≤ (1-a)/2 := by linarith
  unfold curvatureDerivativeOp
  refine (norm_sub_le ((2*((1-a)/2)^i) • gaussianCurvatureOp v ((1-a)/2))
    (a^i • gaussianCurvatureOp v (-a))).trans ?_
  have hp := ContinuousLinearMap.opNorm_smul_le (2*((1-a)/2)^i) (gaussianCurvatureOp v ((1-a)/2))
  have hn := ContinuousLinearMap.opNorm_smul_le (a^i) (gaussianCurvatureOp v (-a))
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2*((1-a)/2)^i)] at hp
  rw [Real.norm_of_nonneg (pow_nonneg ha _)] at hn
  exact (add_le_add (hp.trans (mul_le_of_le_one_right (by positivity)
    (gaussianCurvatureOp_norm v ((1-a)/2)))) (hn.trans
      (mul_le_of_le_one_right (pow_nonneg ha i) (gaussianCurvatureOp_norm v (-a))))).trans
        (curvature_derivative_contraction a ha ha' i hi)

/-- The derivative-space inverse of the curvature operator. This is
the actual Gaussian operator on bounded continuous derivatives,
including at zero Gaussian variance. -/
theorem gaussianCurvatureDerivativeInverse (v : ℝ≥0) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (i : ℕ) (hi : 2 ≤ i)
    (f : ℝ →ᵇ ℝ) :
    ∃ g : ℝ →ᵇ ℝ, ‖g‖ ≤ 2*‖f‖ ∧ ∀ x,
      g x - (2*((1-a)/2)^i * gaussianCurvatureAverage v ((1-a)/2) g x -
        a^i * gaussianCurvatureAverage v (-a) g x) = f x := by
  let T := curvatureDerivativeOp v a i
  have hT := curvatureDerivativeOp_norm v a ha ha' i hi
  have ht : ‖T‖ < 1 := by linarith
  have h := mul_neg_geom_series T ht
  let U := ∑' j : ℕ, T^j
  have hnorm : ‖U‖ ≤ 2 := by
    have hU := tsum_geometric_le_of_norm_lt_one T ht
    have h₁ : ‖(1 : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hp : (1 - ‖T‖)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ (sub_pos.mpr ht)]
      linarith
    change ‖U‖ ≤ _
    linarith
  refine ⟨U f, (U.le_opNorm f).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg f)), ?_⟩
  intro x
  have he := congrArg (fun L : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) => L f x) h
  simpa [U, T, curvatureDerivativeOp, gaussianCurvatureOp_apply] using he

/-- The inverse preserves evenness, as required for the inversion on
the second derivatives of the curvature tests. -/
theorem gaussianCurvatureDerivativeInverse_even (v : ℝ≥0) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (i : ℕ) (hi : 2 ≤ i) (f : ℝ →ᵇ ℝ)
    (hf : ∀ x, f (-x) = f x) :
    ∃ g : ℝ →ᵇ ℝ, ‖g‖ ≤ 2*‖f‖ ∧ (∀ x, g (-x) = g x) ∧ ∀ x,
      g x - (2*((1-a)/2)^i * gaussianCurvatureAverage v ((1-a)/2) g x -
        a^i * gaussianCurvatureAverage v (-a) g x) = f x := by
  obtain ⟨g, hnorm, h⟩ := gaussianCurvatureDerivativeInverse v a ha ha' i hi f
  let gR := g.compContinuous ⟨fun x => -x, continuous_neg⟩
  let T := curvatureDerivativeOp v a i
  have h₁ : g - T g = f := by
    ext x
    simpa [T, curvatureDerivativeOp, gaussianCurvatureOp_apply] using h x
  have h₂ : gR - T gR = f := by
    ext x
    change g (-x) - (2*((1-a)/2)^i * gaussianCurvatureAverage v ((1-a)/2) (fun z => g (-z)) x -
      a^i * gaussianCurvatureAverage v (-a) (fun z => g (-z)) x) = f x
    rw [gaussianCurvatureAverage_reflect v ((1-a)/2) g g.continuous.measurable,
      gaussianCurvatureAverage_reflect v (-a) g g.continuous.measurable, h (-x), hf]
  have he : T (g-gR) = g-gR := by
    rw [map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      have h := sub_eq_sub_iff_add_eq_add.mp (h₁.trans h₂.symm)
      simpa [add_comm] using h.symm)
  have hn := (T.le_opNorm (g-gR)).trans
    (mul_le_mul_of_nonneg_right (curvatureDerivativeOp_norm v a ha ha' i hi) (norm_nonneg _))
  rw [he] at hn
  have hzero : ‖g-gR‖ = 0 := by linarith [norm_nonneg (g-gR)]
  have heq := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine ⟨g, hnorm, ?_, h⟩
  intro x
  exact (congrArg (fun w : ℝ →ᵇ ℝ => w x) heq).symm

end WindowTree
