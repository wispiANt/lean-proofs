module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Joined.PairDefinitions

@[expose] public section

open MeasureTheory ProbabilityTheory
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_gaussian_derivative (F : ℝ → ℝ → ℝ) (v : ℝ≥0) (M decay : ℝ)
    (hF : AllowedWeight F v M decay) (w : ℝ) :
    (∫ x, deriv (F x) w ∂gaussianReal 0 v) = 1 := by
  obtain ⟨hc,hF,_,hmean,hg,hb,_⟩ := hF
  let μ := gaussianReal 0 v
  let H (u x : ℝ) := F x u
  let G (u x : ℝ) := deriv (F x) u
  have hi (u : ℝ) : Integrable (H u) μ := by
    by_cases hu : u = 0
    · rw [hu,show H 0 = (fun _ => 0) from funext fun x => (hF x).1]
      exact integrable_zero _ _ _
    · by_contra hn
      exact hu ((hmean u).symm.trans (integral_undef hn))
  have hmeas : Continuous (G w) :=
    hg.continuous.comp (show Continuous (fun x : ℝ => (x,w)) by fun_prop)
  have hdom (x u : ℝ) : ‖G u x‖ ≤ M := by
    have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hb 0 (by decide) 0 0)
    have hh := hb 0 (by decide) x u
    rw [norm_iteratedFDeriv_zero] at hh
    exact hh.trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hc.le (sq_nonneg _)))))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := H) (F' := G) (s := Set.univ) (bound := fun _ => M) (by simp)
    (Filter.Eventually.of_forall fun u => (hi u).aestronglyMeasurable) (hi w)
    hmeas.aestronglyMeasurable (ae_of_all _ fun x u _ => hdom x u) (integrable_const _)
    (ae_of_all _ fun x u _ => (hF x).2.differentiableAt.hasDerivAt)).2
  rw [show (fun u => ∫ x, H u x ∂μ) = (fun u => u) from funext hmean] at h
  exact h.unique (hasDerivAt_id' w)

end Window.Pairs
