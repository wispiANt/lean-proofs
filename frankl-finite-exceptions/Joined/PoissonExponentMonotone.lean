module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Joined.PoissonComplexExponent

@[expose] public section

/-! Positivity and monotonicity of the signed exponent in §5.1. -/

open Set MeasureTheory ProbabilityTheory
open scoped Interval

noncomputable section

namespace Diffuse

private def jumpKernel (s w : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (1-y)*Real.exp (s*y*w)

private theorem jump_full_kernel_mono (s w : ℝ) :
    MonotoneOn (fun y => (s*y)^2*jumpKernel (s*y) w) (Ici 0) := by
  by_cases hw : w = 0
  · subst w
    intro x hx y hy hxy
    have he (z : ℝ) : jumpKernel (s*z) 0 = ∫ t in (0:ℝ)..1, (1-t) := by
      simp [jumpKernel]
    dsimp only
    rw [he,he]
    have hn : 0 ≤ ∫ t in (0 : ℝ)..1, (1-t) := intervalIntegral.integral_nonneg
      (by norm_num) fun t ht => sub_nonneg.mpr ht.2
    refine mul_le_mul_of_nonneg_right ?_ hn
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) (sq_nonneg _)
  · have he (y : ℝ) : (s*y)^2*jumpKernel (s*y) w =
        (Real.exp (s*w*y)-1-s*w*y)/w^2 := by
      have h := exp_remainder_integral (s*w*y)
      have hker : jumpKernel (s*y) w =
          ∫ t in (0:ℝ)..1, (1-t)*Real.exp (s*w*y*t) := by
        apply intervalIntegral.integral_congr
        intro t _
        change (1-t)*Real.exp (s*y*t*w) = (1-t)*Real.exp (s*w*y*t)
        congr 2 <;> ring
      rw [hker,← h]
      exact (eq_div_iff (pow_ne_zero _ hw)).mpr (by ring)
    simp_rw [he]
    let a := s*w
    let F := fun y : ℝ => (Real.exp (a*y)-1-a*y)/w^2
    have hF (y : ℝ) : HasDerivAt F (a*(Real.exp (a*y)-1)/w^2) y := by
      have hx : HasDerivAt (fun z : ℝ => a*z) a y := hasDerivAt_const_mul a
      convert ((hx.exp.sub_const 1).sub hx).div_const (w^2) using 1
      ring
    exact monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hF y).continuousAt.continuousWithinAt)
      (fun y _ => (hF y).differentiableAt.differentiableWithinAt) (fun y hy => by
        have hy₀ : 0 ≤ y := interior_subset hy
        rw [(hF y).deriv]
        apply div_nonneg _ (sq_nonneg _)
        rcases le_total 0 a with ha|ha
        · exact mul_nonneg ha (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha hy₀)))
        · exact mul_nonneg_of_nonpos_of_nonpos ha
            (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha hy₀))))

theorem poissonExponent_signed_mono (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1 : ℝ) 1)ᶜ = 0) (s : ℝ) :
    MonotoneOn (fun y => poissonExponent κ (s*y)) (Ici 0) := by
  intro x hx y hy hxy
  simp only [poissonExponent,jumpKernel,← integral_const_mul]
  exact integral_mono ((poisson_jumpKernel_integrable κ (s*x) hκ).const_mul _)
    ((poisson_jumpKernel_integrable κ (s*y) hκ).const_mul _) (fun w => jump_full_kernel_mono s w hx hy hxy)

end Diffuse
