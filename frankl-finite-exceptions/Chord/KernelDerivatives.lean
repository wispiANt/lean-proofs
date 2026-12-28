module

public import Chord.AnalyticKernel
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Chord.AnalyticKernel

theorem hasDerivAt_g_mean (μ s : ℝ) :
    HasDerivAt (fun m => g m s) (-g₁ μ s) μ := by
  have hd (m r : ℝ) :
      HasDerivAt (fun x => integrand x r) (-(r * integrand m r)) m := by
    have h := (((hasDerivAt_id m).neg.mul_const r).exp).mul_const (Real.exp r - 1)
    convert h using 1 <;> simp only [integrand, Pi.neg_apply, id_eq, neg_mul] <;> ring
  have hdiff : ContDiff ℝ 1 (Function.uncurry integrand) := by
    unfold Function.uncurry integrand
    fun_prop
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := (volume : Measure ℝ)) (f := integrand) (a := 0) (b := s)
    (univ_mem : (Set.univ : Set ℝ) ∈ 𝓝 μ) hdiff.contDiffOn
  have heq (r : ℝ) : fderiv ℝ (fun m => integrand m r) μ =
      ContinuousLinearMap.toSpanSingleton ℝ (-(r * integrand μ r)) :=
    (hd μ r).hasFDerivAt.fderiv
  have hc : Continuous (fun r => fderiv ℝ (fun m => integrand m r) μ) := by
    simp_rw [heq]
    have hm : Continuous (fun r => -(r * integrand μ r)) := by unfold integrand; fun_prop
    exact (ContinuousLinearMap.toSpanSingletonCLE :
      ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ)).continuous.comp hm
  have hD := h.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)] at hD
  simp_rw [heq, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hD
  rw [intervalIntegral.integral_neg] at hD
  exact hD

end Chord.AnalyticKernel
