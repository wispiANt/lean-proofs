module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped ContDiff

namespace Nonlinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate a spatial jet bound over a fixed cutoff interval.
The bound may depend on the score, but must have a uniform upper bound. -/
theorem norm_iteratedFDeriv_interval_le (F : E → ℝ → ℝ) (N : ℕ) (a b : ℝ)
    (B : E → ℝ) {C : ℝ} (hC : ∀ x, B x ≤ C)
    (hSmooth : ∀ t, ContDiff ℝ (N : ℕ∞ω) (fun x => F x t))
    (hMeas : ∀ x j, j ≤ N → AEStronglyMeasurable
      (fun t => iteratedFDeriv ℝ j (fun x => F x t) x) (volume.restrict (uIoc a b)))
    (hBound : ∀ x t, t ∈ uIoc a b → ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j (fun y => F y t) x‖ ≤ B x) :
    ∀ x j, j ≤ N → ‖iteratedFDeriv ℝ j (fun y => ∫ t in a..b, F y t) x‖ ≤ B x * |b - a| := by
  let μ := volume.restrict (uIoc a b)
  have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc _ _
  let P := fun x t j => iteratedFDeriv ℝ j (fun y => F y t) x
  have eq_interval : (fun y => ∫ t in a..b, F y t) =
      fun y => (if a ≤ b then (1 : ℝ) else -1) * ∫ t, F y t ∂μ := by
    ext x
    unfold μ
    simp only [intervalIntegral_eq_integral_uIoc, smul_eq_mul]
  have ft : HasFTaylorSeriesUpToOn (N : ℕ∞ω) (fun y => ∫ t, F y t ∂μ)
      (fun x j => ∫ t, P x t j ∂μ) univ := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := fun _ _ => C) isOpen_univ
    · intro x _ j hj
      exact hMeas x j (by exact_mod_cast hj)
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      intro x _ j hj
      exact (hBound x t ht j (by exact_mod_cast hj)).trans (hC x)
    · intro j _
      exact integrable_const _
    · filter_upwards [] with t
      exact hasFTaylorSeriesUpToOn_univ_iff.mpr (hSmooth t).ftaylorSeries
  intro x j hj
  have hj' : (j : ℕ∞ω) ≤ N := by exact_mod_cast hj
  have eq := (hasFTaylorSeriesUpToOn_univ_iff.mp ft).eq_iteratedFDeriv hj' x
  rw [eq_interval]
  change ‖iteratedFDeriv ℝ j (fun y => (if a ≤ b then (1 : ℝ) else -1) • ∫ t, F y t ∂μ) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
    ((hasFTaylorSeriesUpToOn_univ_iff.mp ft).contDiff.contDiffAt.of_le hj'), ← eq, norm_smul]
  suffices h : ‖∫ t, P x t j ∂μ‖ ≤ B x * |b - a| by
    split <;> simpa using h
  have h1 := MeasureTheory.norm_integral_le_integral_norm (f := fun t => P x t j) (μ := μ)
  refine h1.trans ?_
  have hi : Integrable (fun t => P x t j) μ :=
    (integrable_const C).mono' (hMeas x j hj) (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      exact (hBound x t ht j hj).trans (hC x))
  have h2 := integral_mono_ae hi.norm (integrable_const (B x)) (by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact hBound x t ht j hj)
  have hm : μ.real univ = |b - a| := by
    unfold μ Measure.real
    rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc, max_sub_min_eq_abs]
    simp [abs_sub_comm]
  simpa [MeasureTheory.integral_const, hm, mul_comm] using h2

/-- Spatial derivatives of a jointly smooth test vary continuously in its
scalar parameter. Differentiate along the first coordinate of the product. -/
theorem continuous_cutoff_jet {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (x : E) (j : ℕ) : Continuous (fun t : ℝ => iteratedFDeriv ℝ j (fun y => F (y, t)) x) := by
  let L := ContinuousLinearMap.inl ℝ E ℝ
  let A := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℝ) (fun _ : Fin j => L)
  have hc : Continuous (fun t : ℝ => A (iteratedFDeriv ℝ j F (x, t))) :=
    A.continuous.comp ((hF.continuous_iteratedFDeriv (by simp)).comp
      (continuous_const.prodMk continuous_id))
  convert hc using 1
  funext t
  let G := fun y : E × ℝ => F (y + (0, t))
  have hG : ContDiff ℝ ∞ G := hF.comp (contDiff_id.add contDiff_const)
  have H := L.iteratedFDeriv_comp_right hG x (i := j) (by simp)
  rw [iteratedFDeriv_comp_add_right] at H
  simpa [G, L, A, Function.comp_def] using H

end Nonlinear
