module

public import Joined.GaussianSum
public import Joined.Tree.CurvatureNormal
public import Joined.Tree.CurvaturePrimitive
public import Joined.Tree.GaussianDerivative

@[expose] public section

open MeasureTheory ProbabilityTheory Window
open scoped NNReal MeasureTheory

namespace WindowTree

/-- The smoothing of the two complementary scores on their union. -/
noncomputable def curvatureAggregateWeight (u : ℝ≥0) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (Nat.cast 2 : ℝ)*(∫ y, f (z/(Nat.cast 2 : ℝ)+y) ∂gaussianReal 0 u)

/-- The aggregate test has the same derivative budget as the row
test, since it evaluates the score at half the aggregate offset. -/
theorem curvature_aggregate_smooth_budget (u : ℝ≥0) (f f₁ f₂ f₃ : ℝ → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h₃ : Measurable f₃)
    (hf : ∀ x, |f x| ≤ B)
    (hderiv : ∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x)
    (hbounds : ∀ x, |f₁ x| ≤ A ∧ |f₂ x| ≤ A ∧ |f₃ x| ≤ A) :
    let g := curvatureAggregateWeight u f
    let g₁ x := (1/2 : ℝ)*curvatureAggregateWeight u f₁ x
    let g₂ x := (1/4 : ℝ)*curvatureAggregateWeight u f₂ x
    let g₃ x := (1/8 : ℝ)*curvatureAggregateWeight u f₃ x
    (∀ x, HasDerivAt g (g₁ x) x ∧ HasDerivAt g₁ (g₂ x) x ∧ HasDerivAt g₂ (g₃ x) x) ∧
    (∀ x, |g₁ x| ≤ A ∧ |g₂ x| ≤ A ∧ |g₃ x| ≤ A) := by
  intro g g₁ g₂ g₃
  let v : ℝ≥0 := (4/3 : ℝ≥0)*u
  have hv : ((1-(1/2 : ℝ)^2).toNNReal*v) = u := by
    apply NNReal.eq
    simp only [v,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat,Real.coe_toNNReal _ (by norm_num : 0 ≤ 1-(1/2 : ℝ)^2)]
    ring
  have hm (F : ℝ → ℝ) (x : ℝ) :
      curvatureAggregateWeight u F x = 2*gaussianCurvatureAverage v (1/2) F x := by
    rw [gaussianCurvatureAverage,hv,curvatureAggregateWeight,Nat.cast_ofNat]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by rw [one_div,inv_mul_eq_div]
  have h₀c : Measurable f := (continuous_iff_continuousAt.mpr fun x => (hderiv x).1.continuousAt).measurable
  have h₁c : Measurable f₁ := (continuous_iff_continuousAt.mpr fun x => (hderiv x).2.1.continuousAt).measurable
  have h₂c : Measurable f₂ := (continuous_iff_continuousAt.mpr fun x => (hderiv x).2.2.continuousAt).measurable
  have hi (F : ℝ → ℝ) (C : ℝ) (hm : Measurable F) (hF : ∀ x, |F x| ≤ C) (x : ℝ) :
      Integrable (fun y => F ((1/2 : ℝ)*x+y)) (gaussianReal 0 ((1-(1/2 : ℝ)^2).toNNReal*v)) :=
    (integrable_const C).mono' (hm.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hF ((1/2 : ℝ)*x+y))
  have hd (F F' : ℝ → ℝ) (C : ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
      (hmeas : Measurable F) (hmeas' : Measurable F')
      (hF₀ : ∀ x, |F x| ≤ C) (hF' : ∀ x, |F' x| ≤ A) (x : ℝ) :
      HasDerivAt (curvatureAggregateWeight u F) ((1/2 : ℝ)*curvatureAggregateWeight u F' x) x := by
    have h := gaussianCurvature_hasDerivAt v (1/2) F F' hF hmeas' A hA
      (fun z => (show ‖F' z‖ ≤ A by simpa only [Real.norm_eq_abs] using hF' z).trans
        (by nlinarith only [mul_nonneg hA (norm_nonneg z)]))
      x (hi F C hmeas hF₀ x)
    have hh := h.const_mul (2 : ℝ)
    rw [show curvatureAggregateWeight u F = (fun y => 2*gaussianCurvatureAverage v (1/2) F y)
      from funext (hm F),hm F' x]
    exact hh.congr_deriv (by ring)
  have hb (F : ℝ → ℝ) (hF : ∀ x, |F x| ≤ A) (x : ℝ) : |curvatureAggregateWeight u F x| ≤ 2*A := by
    rw [curvatureAggregateWeight,Nat.cast_ofNat,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hh := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 u)
      (f := fun y : ℝ => F (x/2+y)) (C := A) (Filter.Eventually.of_forall
        (fun y => by simpa only [Real.norm_eq_abs] using hF (x/2+y)))
    simpa using hh
  constructor
  · intro x
    refine ⟨hd f f₁ B (fun x => (hderiv x).1) h₀c h₁c hf (fun x => (hbounds x).1) x,?_,?_⟩
    · have h := (hd f₁ f₂ A (fun x => (hderiv x).2.1) h₁c h₂c (fun x => (hbounds x).1)
        (fun x => (hbounds x).2.1) x).const_mul (1/2 : ℝ)
      exact h.congr_deriv (by dsimp only [g₂]; ring)
    · have h := (hd f₂ f₃ A (fun x => (hderiv x).2.2) h₂c h₃ (fun x => (hbounds x).2.1)
        (fun x => (hbounds x).2.2) x).const_mul (1/4 : ℝ)
      exact h.congr_deriv (by dsimp only [g₃]; ring)
  · intro x
    dsimp only [g₁,g₂,g₃]
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4),abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/8)]
    exact ⟨by linarith [hb f₁ (fun z => (hbounds z).1) x],
      by linarith [hb f₂ (fun z => (hbounds z).2.1) x],
      by linarith [hb f₃ (fun z => (hbounds z).2.2) x]⟩

set_option maxHeartbeats 650000 in
/-- In the conditional Gaussian reference, weighting the full sum
has the Ornstein–Uhlenbeck parameter (1-a)/2 for the observed score. -/
theorem curvature_aggregate_gaussian_reference (v : ℝ≥0) (a x : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (f : ℝ → ℝ) (hf : Continuous f) (B : ℝ)
    (hfB : ∀ z, |f z| ≤ B)
    (hg : Continuous (curvatureAggregateWeight (((1+a)/2).toNNReal*v) f)) :
    gaussianMean (Real.sqrt ((1-a^2).toNNReal*v : ℝ≥0))
      (fun z => curvatureAggregateWeight (((1+a)/2).toNNReal*v) f ((1-a)*x+z)) =
      2*gaussianCurvatureAverage v ((1-a)/2) f x := by
  let u := ((1-a^2).toNNReal*v)
  let H := curvatureAggregateWeight (((1+a)/2).toNNReal*v) f
  let μ := (1-a)*x
  have h := gaussianCurvatureAggregate v a x ha ha' f hf.measurable
    ((integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall
      fun z => by simpa only [Real.norm_eq_abs] using hfB z))
  change (∫ z, H z ∂gaussianReal μ u) = _ at h
  have hmap := gaussianReal_map_const_add (μ := (0 : ℝ)) (v := u) μ
  rw [zero_add] at hmap
  rw [← h,← hmap,integral_map (by fun_prop) hg.aestronglyMeasurable]
  exact (WindowCompare.gaussian_integral_scaled u (f := fun y => H (μ+y)) (hg.comp (by fun_prop))).symm

end WindowTree
