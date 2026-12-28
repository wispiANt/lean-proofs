module

public import Chord.ChordCurveIntegrationByParts

@[expose] public section

/-! Algebraic forms of the half-line integration-by-parts identity
used for the level-curve derivatives. -/

open MeasureTheory Set

namespace Chord.AnalyticKernel

noncomputable def kernelMomentMean (m s : ℝ) : ℝ := g₁ m s/g m s

theorem hasDerivAt_g₁_argument (m s : ℝ) : HasDerivAt (g₁ m) (s*integrand m s) s := by
  have hC : Continuous (fun r : ℝ => r*integrand m r) := by unfold integrand; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 s)
    hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt

theorem hasDerivAt_kernelMomentMean {m s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (kernelMomentMean m) ((s-kernelMomentMean m s)/kernelRatio m s) s := by
  have hg := g_pos m hs
  have hi := integrand_ne_zero m hs
  convert (hasDerivAt_g₁_argument m s).div (hasDerivAt_g m s) hg.ne' using 1
  · rfl
  · unfold kernelMomentMean kernelRatio
    field_simp [hg.ne',hi]

theorem kernelMomentMean_abs_le (m s : ℝ) : |kernelMomentMean m s| ≤ |s| := by
  by_cases hs : s = 0
  · simp [hs,kernelMomentMean,g₁,g]
  unfold kernelMomentMean
  rw [abs_div,abs_of_pos (g_pos m hs),div_le_iff₀ (g_pos m hs)]
  exact g₁_abs_le m s

theorem kernelMomentMean_pos {m s : ℝ} (hs : 0 < s) : 0 < kernelMomentMean m s := by
  have h := g₁_over_sg_pos m hs.ne'
  unfold kernelMomentMean
  rw [← div_mul_cancel₀ (g₁ m s/g m s) hs.ne']
  rw [div_div, mul_comm (g m s)]
  exact mul_pos h hs

theorem curveIntegrationByParts_mean_form {d : ℕ} {m δ V s : ℝ} (hs : s ≠ 0) :
    curveIntegrationByPartsIntegrand d m δ V (kernelMomentMean m)
      (fun a => (a-kernelMomentMean m a)/kernelRatio m a) s =
      curveWeight d m δ V s*(kernelMomentMean m s*(curveW d m V s+curveJ m δ s)-s) := by
  have hratio : kernelRatio m s ≠ 0 :=
    div_ne_zero (g_pos m hs).ne' (integrand_ne_zero m hs)
  unfold curveIntegrationByPartsIntegrand
  congr 1
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ hratio]
  ring

theorem curveIntegrationByParts_affine_form {d : ℕ} (m δ V A B s : ℝ) :
    curveIntegrationByPartsIntegrand d m δ V (fun a => a*(A+B*a))
      (fun a => A+2*B*a) s =
      curveWeight d m δ V s*
        ((A+B*s)*(s*(curveW d m V s-1+curveJ m δ s)-kernelRatio m s)-s*B*kernelRatio m s) := by
  unfold curveIntegrationByPartsIntegrand
  ring

end Chord.AnalyticKernel
