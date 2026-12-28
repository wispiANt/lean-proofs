module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Joined.Tree.GaussianDerivative
public import Joined.Tree.GaussianInverse

@[expose] public section

open MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped NNReal BoundedContinuousFunction

namespace WindowTree

noncomputable def signedCurvatureOp (v : ℝ≥0) (a : ℝ) (i : ℕ) :
    (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (2*((1-a)/2)^i) • gaussianCurvatureOp v ((1-a)/2) -
    (-a)^i • gaussianCurvatureOp v (-a)

theorem signedCurvatureOp_norm (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1/2)
    (i : ℕ) (hi : 2 ≤ i) : ‖signedCurvatureOp v a i‖ ≤ 1/2 := by
  let b := (1-a)/2
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have h1 := ContinuousLinearMap.opNorm_smul_le (2*b^i) (gaussianCurvatureOp v b)
  have h2 := ContinuousLinearMap.opNorm_smul_le ((-a)^i) (gaussianCurvatureOp v (-a))
  rw [Real.norm_of_nonneg (show 0 ≤ 2*b^i by positivity)] at h1
  rw [norm_pow, norm_neg, Real.norm_of_nonneg ha] at h2
  exact (norm_sub_le _ _).trans ((add_le_add
    (h1.trans (mul_le_of_le_one_right (by positivity) (gaussianCurvatureOp_norm v b)))
    (h2.trans (mul_le_of_le_one_right (by positivity) (gaussianCurvatureOp_norm v (-a))))).trans
      (curvature_derivative_contraction a ha ha₁ i hi))

private theorem gaussianBounded_hasDerivAt (v : ℝ≥0) (t : ℝ) (f f' : ℝ →ᵇ ℝ)
    (h : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (gaussianCurvatureOp v t f) (t * gaussianCurvatureOp v t f' x) x := by
  simp only [gaussianCurvatureOp_apply]
  change HasDerivAt (gaussianCurvatureAverage v t f) (t*gaussianCurvatureAverage v t f' x) x
  refine gaussianCurvature_hasDerivAt v t f f' h f'.continuous.measurable ‖f'‖
    (norm_nonneg _) ?_ x ?_
  · intro z
    exact (f'.norm_coe_le_norm z).trans (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg z)))
  · exact Integrable.of_bound (f.continuous.comp (by fun_prop)).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun y => f.norm_coe_le_norm (t*x+y))

private theorem signedCurvatureOp_hasDerivAt (v : ℝ≥0) (a : ℝ) (i : ℕ)
    (f f' : ℝ →ᵇ ℝ) (h : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (signedCurvatureOp v a i f) (signedCurvatureOp v a (i+1) f' x) x := by
  let b := (1-a)/2
  have hb := gaussianBounded_hasDerivAt v b f f' h x
  have ha := gaussianBounded_hasDerivAt v (-a) f f' h x
  have hh := (hb.const_mul (2*b^i)).sub (ha.const_mul ((-a)^i))
  convert hh using 1
  · rfl
  · simp only [signedCurvatureOp, sub_apply, smul_apply, smul_eq_mul, pow_succ, b]
    ring

private theorem signedCurvatureOp_pow_hasDerivAt (v : ℝ≥0) (a : ℝ) (i j : ℕ)
    (f f' : ℝ →ᵇ ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt ((signedCurvatureOp v a i ^ j) f) ((signedCurvatureOp v a (i+1) ^ j) f' x) x := by
  induction j generalizing x with
  | zero => simpa using hf x
  | succ j ih =>
    rw [pow_succ',pow_succ']
    exact signedCurvatureOp_hasDerivAt v a i _ _ ih x

private theorem signedCurvatureOp_iterate_le (v : ℝ≥0) (a : ℝ)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1/2) (i : ℕ) (hi : 2 ≤ i)
    (j : ℕ) (f : ℝ →ᵇ ℝ) : ‖(signedCurvatureOp v a i ^ j) f‖ ≤ (1/2 : ℝ)^j * ‖f‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ']
    exact ((signedCurvatureOp v a i).le_opNorm _).trans
      ((mul_le_mul (signedCurvatureOp_norm v a ha ha₁ i hi) ih
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq (by ring))

/-- The actual bounded derivative inverse written as a convergent series
of Gaussian averaging operators. -/
noncomputable def signedCurvatureSeries (v : ℝ≥0) (a : ℝ) (i : ℕ) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  ∑' j : ℕ, (signedCurvatureOp v a i ^ j) f

private theorem signedCurvatureSeries_summable (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1/2)
    (i : ℕ) (hi : 2 ≤ i) (f : ℝ →ᵇ ℝ) : Summable (fun j : ℕ => (signedCurvatureOp v a i ^ j) f) :=
  Summable.of_norm_bounded
    (summable_geometric_of_norm_lt_one (x := (1/2 : ℝ)) (by norm_num) |>.mul_right ‖f‖)
    (fun j => signedCurvatureOp_iterate_le v a ha ha₁ i hi j f)

theorem signedCurvatureSeries_eval (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1/2)
    (i : ℕ) (hi : 2 ≤ i) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    signedCurvatureSeries v a i f x = ∑' j : ℕ, (signedCurvatureOp v a i ^ j) f x :=
  (evalCLM ℝ x).map_tsum (signedCurvatureSeries_summable v a ha ha₁ i hi f)

set_option maxHeartbeats 800000 in
/-- Differentiate the Gaussian inverse series termwise. The uniform
geometric majorant applies to every derivative of order at least two,
so successive applications produce the higher derivative bounds. -/
theorem signedCurvatureSeries_hasDerivAt (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1/2)
    (i : ℕ) (hi : 2 ≤ i) (f f' : ℝ →ᵇ ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (signedCurvatureSeries v a i f) (signedCurvatureSeries v a (i+1) f' x) x := by
  have hs := signedCurvatureSeries_summable v a ha ha₁ i hi f
  have hs' : Summable (fun j : ℕ => (1/2 : ℝ)^j * ‖f'‖) :=
    summable_geometric_of_norm_lt_one (x := (1/2 : ℝ)) (by norm_num) |>.mul_right _
  rw [signedCurvatureSeries_eval v a ha ha₁ (i+1) (by omega)]
  have he : (signedCurvatureSeries v a i f : ℝ → ℝ) =
      fun x => ∑' j : ℕ, (signedCurvatureOp v a i ^ j) f x :=
    funext (signedCurvatureSeries_eval v a ha ha₁ i hi f)
  rw [he]
  exact hasDerivAt_tsum (y₀ := (0 : ℝ)) hs'
    (fun j y => signedCurvatureOp_pow_hasDerivAt v a i j f f' hf y)
    (fun j y => ((signedCurvatureOp v a (i+1) ^ j) f').norm_coe_le_norm y |>.trans
      (signedCurvatureOp_iterate_le v a ha ha₁ (i+1) (by omega) j f'))
    ((evalCLM ℝ (0 : ℝ)).summable hs) x

/-- The derivative series is the unique bounded continuous solution of
the corresponding differentiated Gaussian equation. -/
theorem signedCurvatureSeries_eq (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1/2)
    (i : ℕ) (hi : 2 ≤ i) (f : ℝ →ᵇ ℝ) :
    signedCurvatureSeries v a i f - signedCurvatureOp v a i (signedCurvatureSeries v a i f) = f := by
  let T := signedCurvatureOp v a i
  have hs := signedCurvatureSeries_summable v a ha ha₁ i hi f
  have hsum := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero] at hsum
  have he : (∑' j : ℕ, (T^(j+1)) f) = ∑' j : ℕ, T ((T^j) f) := by
    exact tsum_congr (fun j => by rw [pow_succ']; rfl)
  change (∑' j : ℕ, (T^j) f) - T (∑' j : ℕ, (T^j) f) = f
  rw [T.map_tsum hs, ← he]
  apply sub_eq_iff_eq_add.mpr
  simpa [T, add_comm] using hsum.symm

theorem signedCurvatureSeries_unique (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1/2)
    (i : ℕ) (hi : 2 ≤ i) (f g : ℝ →ᵇ ℝ)
    (hg : g - signedCurvatureOp v a i g = f) :
    g = signedCurvatureSeries v a i f := by
  let T := signedCurvatureOp v a i
  let G := signedCurvatureSeries v a i f
  have hG : G - T G = f := signedCurvatureSeries_eq v a ha ha₁ i hi f
  have heq : T (g-G) = g-G := by
    rw [map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      have h := sub_eq_sub_iff_add_eq_add.mp (hg.trans hG.symm)
      simpa [T,add_comm] using h.symm)
  have h := (T.le_opNorm (g-G)).trans
    (mul_le_mul_of_nonneg_right (signedCurvatureOp_norm v a ha ha₁ i hi) (norm_nonneg _))
  rw [heq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (g-G)]))

theorem signedCurvatureSeries_norm (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha₁ : a ≤ 1/2)
    (i : ℕ) (hi : 2 ≤ i) (f : ℝ →ᵇ ℝ) :
    ‖signedCurvatureSeries v a i f‖ ≤ 2*‖f‖ := by
  have h := signedCurvatureSeries_eq v a ha ha₁ i hi f
  let G := signedCurvatureSeries v a i f
  let T := signedCurvatureOp v a i
  have hg : G = T G + f := by change G - T G = f at h; rw [sub_eq_iff_eq_add] at h; exact h.trans (add_comm _ _)
  have hh : ‖T G‖ ≤ (1/2 : ℝ)*‖G‖ :=
    (T.le_opNorm G).trans (mul_le_mul_of_nonneg_right
      (signedCurvatureOp_norm v a ha ha₁ i hi) (norm_nonneg _))
  have hnorm : ‖G‖ ≤ ‖T G‖ + ‖f‖ := by
    conv_lhs => rw [hg]
    exact norm_add_le _ _
  change ‖G‖ ≤ _
  linarith

end WindowTree
