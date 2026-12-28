module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Joined.Components

@[expose] public section

/-! The dimension-free change of the first Gaussian moment in §6.2. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff

noncomputable section

namespace Diffuse

/-- Taking the first Gaussian moment loses at most the square root of the
mass of the symmetric difference of two events. -/
theorem gaussian_moment_symmDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} (g : Ω → Vec N)
    (hg : MeasurePreserving g μ (stdGaussian (Vec N)))
    (E T : Set Ω) (hE : MeasurableSet E) (hT : MeasurableSet T) :
    ‖(∫ x in E, g x ∂μ) - ∫ x in T, g x ∂μ‖ ≤ Real.sqrt (μ.real (E ∆ T)) := by
  let m := (∫ x in E, g x ∂μ) - ∫ x in T, g x ∂μ
  let L : StrongDual ℝ (Vec N) := innerSL ℝ m
  have hgm₀ : Integrable id (stdGaussian (Vec N)) := IsGaussian.integrable_id
  have hgm : Integrable g μ := (hg.integrable_comp hgm₀.aestronglyMeasurable).mpr hgm₀
  have hL : MemLp (L ∘ g) 2 μ :=
    (IsGaussian.memLp_dual (stdGaussian (Vec N)) L 2 (by simp)).comp_measurePreserving hg
  let a := hL.toLp _
  let e := indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ)
  let t := indicatorConstLp 2 hT (measure_ne_top μ T) (1 : ℝ)
  have haSq : ‖a‖ ^ 2 = ‖m‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have heq : (∫ x, inner ℝ (a x) (a x) ∂μ) = ∫ x, (L (g x)) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hL.coeFn_toLp] with x hx
      simp [a, hx, pow_two]
    have hmap := integral_map (μ := μ) (f := fun y : Vec N => (L y) ^ 2)
      hg.measurable.aemeasurable (by fun_prop)
    rw [heq, ← hmap, hg.map_eq]
    rw [← variance_of_integral_eq_zero L.continuous.measurable.aemeasurable
      (integral_strongDual_stdGaussian L), variance_dual_stdGaussian]
    exact congrArg (fun r : ℝ => r ^ 2) (innerSL_apply_norm ℝ m)
  have ha : ‖a‖ = ‖m‖ := by nlinarith [norm_nonneg a, norm_nonneg m]
  have het : ‖e - t‖ = Real.sqrt (μ.real (E ∆ T)) := by
    rw [← dist_eq_norm, dist_indicatorConstLp_eq_norm, norm_indicatorConstLp (by norm_num)
      (by simp)]
    simp [measureReal_def, Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hinner : inner ℝ a (e - t) = ‖m‖ ^ 2 := by
    rw [inner_sub_right, L2.inner_def, L2.inner_def]
    have hcalc (S : Set Ω) (hS : MeasurableSet S) :
        (∫ x, inner ℝ (a x) ((indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℝ)) x) ∂μ) =
          L (∫ x in S, g x ∂μ) := by
      rw [← L.integral_comp_comm hgm.integrableOn, ← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [hL.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hS)
        (hμs := measure_ne_top μ S) (c := (1 : ℝ))] with x hx hxs
      by_cases h : x ∈ S <;> simp [a, hx, hxs, h]
    rw [hcalc E hE, hcalc T hT, ← map_sub]
    exact real_inner_self_eq_norm_sq m
  have h := real_inner_le_norm a (e - t)
  rw [ha, het, hinner, pow_two] at h
  change ‖m‖ ≤ _
  by_cases hm : ‖m‖ = 0
  · rw [hm]
    positivity
  · exact le_of_mul_le_mul_left h (lt_of_le_of_ne (norm_nonneg m) (Ne.symm hm))

end Diffuse
