module

public import Joined.Tree.CurvaturePrimitive

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BoundedContinuousFunction

namespace WindowTree

private theorem even_derivative_zero {f : ℝ → ℝ} {d : ℝ}
    (hf : ∀ x, f (-x) = f x) (hd : HasDerivAt f d 0) : d = 0 := by
  have hn : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have hd' : HasDerivAt f d (-(0 : ℝ)) := by simpa using hd
  have h := hd'.comp (0 : ℝ) hn
  have he : (f ∘ (fun x : ℝ => -x)) = f := funext hf
  rw [he, mul_neg, mul_one] at h
  linarith [hd.unique h]

/-- The even Gaussian-centred inverse of the curvature operator, with
its value and derivative bounds. The input is twice differentiable
with bounded continuous derivatives through order two. -/
theorem gaussianCurvatureKernelInverse (v : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (f f₁ f₂ : ℝ →ᵇ ℝ) (hef : ∀ x, f (-x) = f x) (hef₂ : ∀ x, f₂ (-x) = f₂ x)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) :
    ∃ (g g₁ : ℝ → ℝ) (g₂ : ℝ →ᵇ ℝ),
      (∀ x, HasDerivAt g (g₁ x) x) ∧ (∀ x, HasDerivAt g₁ (g₂ x) x) ∧
      (∀ x, g (-x) = g x) ∧ (∫ y, g y ∂gaussianReal 0 v) = 0 ∧
      (∀ x, ‖g x‖ ≤ 2*‖f₂‖*(x^2+v)) ∧ (∀ x, ‖g₁ x‖ ≤ 2*‖f₂‖*‖x‖) ∧
      ‖g₂‖ ≤ 2*‖f₂‖ ∧
      (∀ x, g₂ x - (2*((1-a)/2)^2 * gaussianCurvatureAverage v ((1-a)/2) g₂ x -
        a^2 * gaussianCurvatureAverage v (-a) g₂ x) = f₂ x) ∧
      ∀ x, g x + gaussianCurvatureAverage v (-a) g x -
        2*gaussianCurvatureAverage v ((1-a)/2) g x =
        f x - ∫ y, f y ∂gaussianReal 0 v := by
  let b := (1-a)/2
  obtain ⟨g₂,hg₂,heg₂,hInv⟩ :=
    gaussianCurvatureDerivativeInverse_even v a ha ha' 2 (by decide) f₂ hef₂
  let g := gaussianCenteredPrimitive v g₂
  let g₁ := originPrimitive g₂
  have hD (x : ℝ) : HasDerivAt g (g₁ x) x := gaussianCenteredPrimitive_deriv v g₂ x
  have hD₁ (x : ℝ) : HasDerivAt g₁ (g₂ x) x := originPrimitive_hasDerivAt _ g₂.continuous x
  have hEven : ∀ x, g (-x) = g x := gaussianCenteredPrimitive_even v g₂ heg₂
  have hMean : ∫ x, g x ∂gaussianReal 0 v = 0 := gaussianCenteredPrimitive_mean v g₂
  have hGc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  have hg₁c : Continuous g₁ := continuous_iff_continuousAt.mpr (fun x => (hD₁ x).continuousAt)
  have hg (x : ℝ) : ‖g x‖ ≤ ‖g₂‖*(x^2+v) := gaussianCenteredPrimitive_growth v g₂ x
  have hg₁ (x : ℝ) : ‖g₁ x‖ ≤ ‖g₂‖*‖x‖ := originPrimitive_bound g₂ x
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hb₁ : |b| ≤ 1 := by rw [abs_of_nonneg hb]; dsimp [b]; linarith
  have ha₁ : |-a| ≤ 1 := by rw [abs_neg, abs_of_nonneg ha]; linarith
  have hGrow (x : ℝ) : ‖g x‖ ≤ ‖g₂‖*(1+(v : ℝ))*(1+x^2) := by
    refine (hg x).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    nlinarith [mul_nonneg (sq_nonneg x) (NNReal.coe_nonneg v)]
  have hGrow₁ (x : ℝ) : ‖g₁ x‖ ≤ ‖g₂‖*(1+x^2) := by
    refine (hg₁ x).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs x, sq_nonneg (|x|-1)]
  have hInt : Integrable g (gaussianReal 0 v) :=
    gaussian_integrable_quadratic 0 _ v g hGc.measurable hGrow
  have hIntf : Integrable f (gaussianReal 0 v) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable _ (Filter.Eventually.of_forall f.norm_coe_le_norm)
  let P (t : ℝ) (u : ℝ → ℝ) := gaussianCurvatureAverage v t u
  have hPD (t x : ℝ) : HasDerivAt (P t g) (t*P t g₁ x) x := by
    refine gaussianCurvature_hasDerivAt v t g g₁ hD hg₁c.measurable ‖g₂‖ (norm_nonneg _) ?_ x ?_
    · intro z
      exact (hg₁ z).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    · exact gaussian_integrable_affine_quadratic 0 (t*x) _ _ g hGc.measurable
        (by positivity) hGrow
  have hPD₁ (t x : ℝ) : HasDerivAt (P t g₁) (t*P t g₂ x) x := by
    refine gaussianCurvature_hasDerivAt v t g₁ g₂ hD₁ g₂.continuous.measurable ‖g₂‖ (norm_nonneg _) ?_ x ?_
    · intro z
      exact (g₂.norm_coe_le_norm z).trans (by nlinarith [mul_nonneg (norm_nonneg g₂) (norm_nonneg z)])
    · exact gaussian_integrable_affine_quadratic 0 (t*x) _ _ g₁ hg₁c.measurable
        (by positivity) hGrow₁
  let u (x : ℝ) := g x + P (-a) g x - 2*P b g x - f x
  let u₁ (x : ℝ) := g₁ x + (-a)*P (-a) g₁ x - 2*(b*P b g₁ x) - f₁ x
  have huD (x : ℝ) : HasDerivAt u (u₁ x) x :=
    (((hD x).add (hPD (-a) x)).sub ((hPD b x).const_mul 2)).sub (hf x)
  have huD₁ (x : ℝ) : HasDerivAt u₁ 0 x := by
    have hInv' : g₂ x - (2*b^2 * P b g₂ x - a^2 * P (-a) g₂ x) = f₂ x := hInv x
    have h := (((hD₁ x).add ((hPD₁ (-a) x).const_mul (-a))).sub
      (((hPD₁ b x).const_mul b).const_mul 2)).sub (hf₁ x)
    convert h using 1
    linarith only [hInv']
  have huEven (x : ℝ) : u (-x) = u x := by
    have hRef (t : ℝ) : P t g (-x) = P t g x := by
      rw [show P t g (-x) = P t (fun z => g (-z)) x from
        (gaussianCurvatureAverage_reflect v t g hGc.measurable x).symm]
      simp only [hEven]
    simp only [u,hEven,hRef,hef]
  have hu₁zero : u₁ 0 = 0 := even_derivative_zero huEven (huD 0)
  have hu₁ (x : ℝ) : u₁ x = 0 := (is_const_of_deriv_eq_zero
    (fun x => (huD₁ x).differentiableAt) (fun x => (huD₁ x).deriv) x 0).trans hu₁zero
  have huConst (x : ℝ) : u x = u 0 := is_const_of_deriv_eq_zero
    (fun x => (huD x).differentiableAt) (fun x => (huD x).deriv.trans (hu₁ x)) x 0
  have huMean : u 0 = -(∫ y, f y ∂gaussianReal 0 v) := by
    have hIa := gaussianCurvatureAverage_integrable v (-a) ha₁ g hGc.measurable hInt
    have hIb := gaussianCurvatureAverage_integrable v b hb₁ g hGc.measurable hInt
    have hMa := gaussianCurvatureAverage_mean v (-a) ha₁ g hGc.measurable hInt
    have hMb := gaussianCurvatureAverage_mean v b hb₁ g hGc.measurable hInt
    calc
      _ = ∫ y, u y ∂gaussianReal 0 v := by simp [huConst]
      _ = _ := by
        let B := fun y => 2*P b g y
        have hB : Integrable B (gaussianReal 0 v) := hIb.const_mul 2
        have h₁ := integral_add hInt hIa
        have h₂ := integral_sub (hInt.add hIa) hB
        have h₃ := integral_sub ((hInt.add hIa).sub hB) hIntf
        simp only [Pi.add_apply, Pi.sub_apply] at h₂ h₃
        change (∫ y, g y + gaussianCurvatureAverage v (-a) g y - B y - f y
          ∂gaussianReal 0 v) = _
        rw [h₃, h₂, h₁]
        dsimp only [P, B]
        rw [integral_const_mul, hMa, hMb, hMean]
        ring
  refine ⟨g,g₁,g₂,hD,hD₁,hEven,hMean,?_,?_,hg₂,hInv,?_⟩
  · intro x
    exact (hg x).trans (mul_le_mul_of_nonneg_right hg₂ (by positivity))
  · intro x
    exact (hg₁ x).trans (mul_le_mul_of_nonneg_right hg₂ (norm_nonneg _))
  · intro x
    have h := (huConst x).trans huMean
    dsimp [u,P,b] at h
    linarith only [h]

end WindowTree
