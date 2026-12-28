module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Tactic
public import Joined.Tree.GaussianCurvature

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace WindowTree

/-- Differentiate the actual Gaussian smoothing kernel. A linear bound
on the input derivative is enough, since the Gaussian noise has a first
absolute moment. Applying the result twice gives the factor t² on the
second derivative. -/
theorem gaussianCurvature_hasDerivAt (v : ℝ≥0) (t : ℝ) (f f' : ℝ → ℝ)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hmeas : Measurable f')
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖f' z‖ ≤ C*(1+‖z‖))
    (x : ℝ) (hi : Integrable (fun y => f (t*x+y)) (gaussianReal 0 ((1-t^2).toNNReal*v))) :
    HasDerivAt (gaussianCurvatureAverage v t f)
      (t * gaussianCurvatureAverage v t f' x) x := by
  let μ := gaussianReal 0 ((1-t^2).toNNReal*v)
  let F (s y : ℝ) := f (t*s+y)
  let F' (s y : ℝ) := t*f' (t*s+y)
  let B (y : ℝ) := ‖t‖*C*(1+‖t‖*(‖x‖+1)+‖y‖)
  have hB : Integrable B μ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := (1-t^2).toNNReal*v) 1)
    have hid : Integrable (id : ℝ → ℝ) μ := (memLp_one_iff_integrable.mp (by exact_mod_cast h))
    exact ((integrable_const _).add hid.norm).const_mul _
  have ht : Continuous f := continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt
  have hm : ∀ᶠ s in 𝓝 x, AEStronglyMeasurable (F s) μ := Eventually.of_forall fun s =>
    (ht.comp (show Continuous (fun y : ℝ => t*s+y) by fun_prop)).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (F' x) μ := by
    exact ((hmeas.comp (show Measurable (fun y : ℝ => t*x+y) by fun_prop)).const_mul _).aestronglyMeasurable
  have hb : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball x 1, ‖F' s y‖ ≤ B y := by
    apply Eventually.of_forall
    intro y s hs
    have hnear : ‖s-x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hns : ‖s‖ ≤ ‖x‖+1 := by
      calc
        _ ≤ ‖s-x‖+‖x‖ := by simpa [sub_add_cancel] using norm_add_le (s-x) x
        _ ≤ _ := by linarith
    have harg : ‖t*s+y‖ ≤ ‖t‖*(‖x‖+1)+‖y‖ := by
      exact (norm_add_le (t*s) y).trans (by
        rw [norm_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_left hns (norm_nonneg _)) _)
    dsimp [F', B]
    rw [abs_mul, mul_assoc]
    have hh : C * (1 + ‖t*s+y‖) ≤ C * (1 + ‖t‖ * (‖x‖ + 1) + ‖y‖) :=
      mul_le_mul_of_nonneg_left (by linarith [harg]) hC
    exact mul_le_mul_of_nonneg_left ((hbound _).trans hh) (abs_nonneg _)
  have hd : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball x 1, HasDerivAt (F · y) (F' s y) s := by
    apply Eventually.of_forall
    intro y s _
    have h : HasDerivAt (fun z : ℝ => t*z+y) t s := by
      simpa using (((hasDerivAt_id s).const_mul t).add_const y)
    change HasDerivAt (f ∘ fun z : ℝ => t*z+y) (t*f' (t*s+y)) s
    rw [mul_comm t]
    exact (hf (t*s+y)).comp s h
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (bound := B) (Metric.ball_mem_nhds x (by norm_num)) hm hi hm' hb hB hd
  have h' := h.2
  change HasDerivAt (gaussianCurvatureAverage v t f)
    (∫ y, t*f' (t*x+y) ∂μ) x at h'
  rwa [integral_const_mul] at h'

end WindowTree
