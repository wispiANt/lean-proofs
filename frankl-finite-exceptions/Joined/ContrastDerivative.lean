module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.Allowed

@[expose] public section

open MeasureTheory
open scoped Interval

namespace Window.Pairs
noncomputable section

private theorem contrast_primitive_measurable (A η : ℝ → ℝ)
    (hA : Measurable A) (hη : Measurable η) (w : ℝ) :
    StronglyMeasurable (fun t => contrastPrimitive A η t w) := by
  let F (t u : ℝ) := η u * (Real.exp (A t * u) - 1)
  have hF : Measurable (fun tu : ℝ × ℝ => F tu.1 tu.2) := by dsimp [F]; fun_prop
  by_cases hw : 0 ≤ w
  · simp only [contrastPrimitive, intervalIntegral.integral_of_le hw]
    exact hF.stronglyMeasurable.integral_prod_right'
  · simp only [contrastPrimitive, intervalIntegral.integral_of_ge (le_of_not_ge hw)]
    exact hF.stronglyMeasurable.integral_prod_right'.neg

theorem compensated_moment_derivative (μ : Measure ℝ)
    (H l A η B : ℝ → ℝ) (hH : Measurable H) (hl : Measurable l)
    (hA : Measurable A) (hη : Continuous η) (hB : Integrable B μ)
    (hdom : ∀ t u, |l t * H t * (η u * (Real.exp (A t * u) - 1))| ≤ B t)
    (w : ℝ) :
    Integrable (fun t => l t * H t * contrastPrimitive A η t w) μ ∧
    HasDerivAt (fun u => ∫ t, l t * H t * contrastPrimitive A η t u ∂μ)
      (∫ t, l t * H t * (η w * (Real.exp (A t * w) - 1)) ∂μ) w := by
  let F (u t : ℝ) := l t * H t * contrastPrimitive A η t u
  let F' (u t : ℝ) := l t * H t * (η u * (Real.exp (A t * u) - 1))
  have hMeas (u : ℝ) : StronglyMeasurable (F u) :=
    (hl.mul hH).stronglyMeasurable.mul (contrast_primitive_measurable A η hA hη.measurable u)
  have hF (t : ℝ) : |F w t| ≤ B t * |w| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := w) (f := fun u => F' u t)
      (fun u _ => by simpa only [Real.norm_eq_abs, F'] using hdom t u)
    simpa only [F', F, contrastPrimitive, intervalIntegral.integral_const_mul,
      Real.norm_eq_abs, sub_zero] using h
  have hInt : Integrable (F w) μ := (hB.mul_const _).mono' (hMeas w).aestronglyMeasurable
    (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hF t)
  refine ⟨hInt, ?_⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Set.univ) (by simp)
    (Filter.Eventually.of_forall fun u => (hMeas u).aestronglyMeasurable) hInt
    (by have hηm := hη.measurable; dsimp [F']; exact Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun t u _ => by simpa only [Real.norm_eq_abs, F'] using hdom t u)
    hB (ae_of_all _ fun t u _ => (contrast_primitive_derivative A η hη t u).const_mul (l t * H t))).2

/-- The actual derivative in the compensated-weight formula, with the
differentiation of the correction integral justified by domination. -/
theorem compensated_weight_derivative (μ : Measure ℝ)
    (H l b A η B : ℝ → ℝ) (κ : ℝ)
    (hH : Measurable H) (hl : Measurable l) (hA : Measurable A)
    (hη : Continuous η) (hB : Integrable B μ)
    (hdom : ∀ t u, |l t * H t * (η u * (Real.exp (A t * u) - 1))| ≤ B t)
    (t w : ℝ) :
    HasDerivAt (compensatedWeight μ H l b A η κ t)
      ((H t + (l t * H t * (η w * (Real.exp (A t * w) - 1)) -
        (b t / (∫ y, b y ∂μ)) * (∫ x, l x * H x * (η w * (Real.exp (A x * w) - 1)) ∂μ))) /
          (1 - κ)) w := by
  have hprimitive := (contrast_primitive_derivative A η hη t w).const_mul (l t * H t)
  have hmoment := (compensated_moment_derivative μ H l A η B hH hl hA hη hB hdom w).2
  have hlinear : HasDerivAt (fun w => H t * w) (H t) w := by
    simpa using (hasDerivAt_id w).const_mul (H t)
  exact (hlinear.add (hprimitive.sub (hmoment.const_mul (b t / (∫ y, b y ∂μ))))).div_const _

/-- The scalar positivity step in §32.3. On the support of the
normalizing bump, the outer cutoff vanishes and the correction is
absorbed by the lower bound on the Gaussian weight. -/
theorem compensated_weight_derivative_nonneg (H l g η u m h₀ G : ℝ)
    (hH : 0 ≤ H) (hl : 0 ≤ l) (hl₁ : l ≤ 1) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hg : 0 ≤ g) (hgG : g ≤ G) (_hG : 0 ≤ G)
    (hbump : g ≠ 0 → l = 0 ∧ h₀ ≤ H) (hm : G * |m| ≤ h₀) :
    0 ≤ H + (l * H * (η * (Real.exp u - 1)) - g * m) := by
  by_cases h : g = 0
  · rw [h, zero_mul, sub_zero]
    have hlη : l * η ≤ 1 := by nlinarith [mul_le_mul hl₁ hη₁ hη (by norm_num : 0 ≤ (1 : ℝ))]
    have hh : 0 ≤ H * (1 - l * η) + H * l * η * Real.exp u := by positivity
    convert hh using 1; ring
  · obtain ⟨rfl, hlow⟩ := hbump h
    have hm' := (mul_le_mul_of_nonneg_left (le_abs_self m) hg).trans
      (mul_le_mul_of_nonneg_right hgG (abs_nonneg m))
    simp only [zero_mul, zero_sub]
    linarith only [hm', hm, hlow]

end
end Window.Pairs
