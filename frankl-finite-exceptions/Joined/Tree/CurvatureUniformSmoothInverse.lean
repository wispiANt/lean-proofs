module

public import Joined.Tree.CurvatureAllDerivatives

@[expose] public section

open MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped NNReal BoundedContinuousFunction

namespace WindowTree

private theorem curvature_gaussian_rescale (v : ℝ≥0) (s t x : ℝ) (g : ℝ → ℝ)
    (hg : Continuous g) :
    gaussianCurvatureAverage v t (fun z => g (s*z)) x =
      gaussianCurvatureAverage (((s^2).toNNReal)*v) t g (s*x) := by
  unfold gaussianCurvatureAverage
  let Q : ℝ≥0 := (1-t^2).toNNReal*v
  have he (y : ℝ) : g (s*(t*x+y)) = g (t*(s*x)+s*y) := by ring_nf
  simp_rw [he]
  have hm : AEMeasurable (fun y : ℝ => s*y) (gaussianReal 0 Q) := by fun_prop
  have hu : AEStronglyMeasurable (fun y => g (t*(s*x)+y))
      (Measure.map (fun y : ℝ => s*y) (gaussianReal 0 Q)) :=
    (hg.comp (by fun_prop)).aestronglyMeasurable
  change (∫ y, g (t*(s*x)+s*y) ∂gaussianReal 0 Q) = _
  rw [← integral_map hm hu,gaussianReal_map_const_mul,mul_zero]
  have heq : NNReal.mk (s^2) (sq_nonneg s) = (s^2).toNNReal := NNReal.eq (by
    rw [Real.coe_toNNReal _ (sq_nonneg s)]
    rfl)
  rw [heq]
  exact congrArg (fun n => ∫ y, g (t*(s*x)+y) ∂gaussianReal 0 n) (by dsimp [Q]; ring)

/-- The high derivatives of the Gaussian inverse are uniformly
bounded when the curvature parameter ranges over a fixed
bounded interval. Rescaling reduces the construction to c = 1. -/
theorem gaussian_curvature_uniform_smooth_inverse (C : ℝ) (hC : 0 < C) :
    ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ (c : ℝ), 0 < c → c ≤ C →
      ∀ (v : ℝ≥0) (a : ℝ), 0 ≤ a → a ≤ 1/2 →
      ∃ (g g₁ : ℝ → ℝ) (gD : ℕ → ℝ →ᵇ ℝ),
        (∀ x, HasDerivAt g (g₁ x) x) ∧ (∀ x, HasDerivAt g₁ (gD 2 x) x) ∧
        (∀ i ≥ 2, ∀ x, HasDerivAt (gD i) (gD (i+1) x) x) ∧
        (∀ x, g (-x) = g x) ∧ (∫ y, g y ∂gaussianReal 0 v) = 0 ∧
        (∀ x, ‖g x‖ ≤ 6*c*(x^2+v)) ∧ (∀ x, ‖g₁ x‖ ≤ 6*c*‖x‖) ∧
        (∀ i ≥ 2, ‖gD i‖ ≤ B i) ∧
        ∀ x, g x + gaussianCurvatureAverage v (-a) g x -
          2*gaussianCurvatureAverage v ((1-a)/2) g x =
        curvaturePhi c x - ∫ y, curvaturePhi c y ∂gaussianReal 0 v := by
  obtain ⟨B₀,hB₀,hsol⟩ := gaussian_curvature_smooth_solution 1 one_pos
  refine ⟨fun i => (Real.sqrt C)^i*B₀ i,fun i => mul_nonneg (by positivity) (hB₀ i),?_⟩
  intro c hc hcC v a ha ha'
  let s := Real.sqrt c
  let V := c.toNNReal*v
  obtain ⟨f,f₁,fD,hf,hf₁,hfD,he,hm,hgrow,hgrow₁,hbound,hinv⟩ := hsol V a ha ha'
  let g (x : ℝ) := f (s*x)
  let g₁ (x : ℝ) := s*f₁ (s*x)
  let D (i : ℕ) : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => s^i*fD i (s*x),by fun_prop⟩
    (2*(s^i*‖fD i‖))
    (dist_le_two_norm' (fun x => by
      change ‖s^i*fD i (s*x)‖ ≤ _
      rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ s^i)]
      exact mul_le_mul_of_nonneg_left (norm_coe_le_norm _ _) (by positivity)))
  have hh (x : ℝ) : HasDerivAt (fun y : ℝ => s*y) s x := by simpa using (hasDerivAt_id x).const_mul s
  have hc₂ : s^2 = c := Real.sq_sqrt hc.le
  have hV : (V : ℝ) = c*(v : ℝ) := by simp only [V,NNReal.coe_mul,Real.coe_toNNReal _ hc.le]
  have hphi (x : ℝ) : curvaturePhi 1 (s*x) = curvaturePhi c x := by
    unfold curvaturePhi
    congr 1
    rw [mul_pow,hc₂]
    ring
  have hmap (F : ℝ → ℝ) (hF : Continuous F) :
      (∫ y, F (s*y) ∂gaussianReal 0 v) = ∫ y, F y ∂gaussianReal 0 V := by
    rw [← integral_map (show AEMeasurable (fun y : ℝ => s*y) (gaussianReal 0 v) by fun_prop)
      hF.aestronglyMeasurable,gaussianReal_map_const_mul,mul_zero]
    have hef : NNReal.mk (s^2) (sq_nonneg s) = c.toNNReal := NNReal.eq (by
      change s^2 = (c.toNNReal : ℝ)
      rw [Real.coe_toNNReal _ hc.le,hc₂])
    rw [hef]
  have hfcont : Continuous f := (show Differentiable ℝ f from fun x => (hf x).differentiableAt).continuous
  refine ⟨g,g₁,D,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have h := (hf (s*x)).comp x (hh x)
    simpa only [g,g₁,Function.comp_def,mul_comm] using h
  · intro x
    have h := ((hf₁ (s*x)).comp x (hh x)).const_mul s
    change HasDerivAt g₁ (s*(fD 2 (s*x)*s)) x at h
    have he : D 2 x = s*(fD 2 (s*x)*s) := by
      change s^2*fD 2 (s*x) = _
      ring
    rw [he]
    exact h
  · intro i hi x
    have h := ((hfD i hi (s*x)).comp x (hh x)).const_mul (s^i)
    change HasDerivAt (D i) (s^i*(fD (i+1) (s*x)*s)) x at h
    have he : D (i+1) x = s^i*(fD (i+1) (s*x)*s) := by
      change s^(i+1)*fD (i+1) (s*x) = _
      rw [pow_succ]
      ring
    rw [he]
    exact h
  · intro x
    simp only [g,mul_neg,he]
  · exact (hmap f hfcont).trans hm
  · intro x
    have h := hgrow (s*x)
    change ‖g x‖ ≤ _ at h
    rw [mul_one,mul_pow,hc₂,hV] at h
    exact h.trans_eq (by ring)
  · intro x
    change ‖s*f₁ (s*x)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h := mul_le_mul_of_nonneg_left (hgrow₁ (s*x)) (Real.sqrt_nonneg c)
    rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_one] at h
    exact h.trans_eq (by
      calc s*(6*(s*‖x‖)) = 6*(s^2)*‖x‖ := by ring
           _ = _ := by rw [hc₂])
  · intro i hi
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity) (hB₀ i))).mpr
    intro x
    change ‖s^i*fD i (s*x)‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ s^i)]
    exact mul_le_mul ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hcC) i))
      ((norm_coe_le_norm _ _).trans (hbound i hi)) (norm_nonneg _) (by positivity)
  · intro x
    change g x+gaussianCurvatureAverage v (-a) (fun z => f (s*z)) x-
      2*gaussianCurvatureAverage v ((1-a)/2) (fun z => f (s*z)) x = _
    rw [curvature_gaussian_rescale v s (-a) x f hfcont,
      curvature_gaussian_rescale v s ((1-a)/2) x f hfcont,hc₂]
    have h := hinv (s*x)
    rw [hphi] at h
    rw [← hmap (curvaturePhi 1) (by unfold curvaturePhi; fun_prop)] at h
    simpa only [g,hphi] using h

end WindowTree
