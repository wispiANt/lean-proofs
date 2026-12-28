module

public import FixedProof.Compose.RowFix
public import FixedProof.JetIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

open Finset
open scoped ContDiff

namespace Nonlinear

variable {r : ℕ}

/-- Convert operator-norm bounds to the repeated directional derivatives
used by the Theorem 57′ implementation. -/
theorem wt_of_iterated : ∀ {k : ℕ} {F : (Fin r → ℝ) → ℝ} {C : ℝ},
    ContDiff ℝ ∞ F →
    (∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j F x‖ ≤ C / (1 + ‖x‖ ^ 2)) →
    Last.Comp.Wt k F C
  | 0, _, _, _, h => fun x => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h 0 le_rfl x
  | k + 1, F, C, hF, h => by
    refine ⟨fun x => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h 0 (by omega) x,
      hF.differentiable (by simp), ?_⟩
    intro v hv
    let A := ContinuousLinearMap.apply ℝ ℝ v
    have hfd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
    have hdiff : ContDiff ℝ ∞ (fun x => fderiv ℝ F x v) := A.contDiff.comp hfd
    apply wt_of_iterated hdiff
    intro j hj x
    calc
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ F) x‖ :=
        norm_iteratedFDeriv_clm_apply_const hfd.contDiffAt (by simp)
      _ ≤ ‖iteratedFDeriv ℝ j (fderiv ℝ F) x‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hv
      _ ≤ _ := by rw [norm_iteratedFDeriv_fderiv]; exact h _ (by omega) x

open MeasureTheory Set intervalIntegral in
/-- A dominated spatial-jet bound on the cutoff derivative suffices for
Theorem 57′. The derivative is integrated over the interval between
the two cutoff values. -/
theorem smo_of_integral_cutoff {F G : ℝ → (Fin r → ℝ) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hSmooth : ∀ z, ContDiff ℝ ∞ (F z))
    (hZero : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k (F 0) x‖ ≤ C / (1 + ‖x‖ ^ 2))
    (hG : ∀ z, ContDiff ℝ (3 : ℕ∞ω) (G z))
    (hDeriv : ∀ x z, HasDerivAt (fun u => F u x) (G z x) z)
    (hContinuous : ∀ x, Continuous (fun z => G z x))
    (hMeas : ∀ x j, j ≤ 3 → ∀ a b, AEStronglyMeasurable
      (fun z => iteratedFDeriv ℝ j (G z) x) (volume.restrict (uIoc a b)))
    (hBounds : ∀ x z j, j ≤ 3 → ‖iteratedFDeriv ℝ j (G z) x‖ ≤ C / (1 + ‖x‖ ^ 2)) :
    Last.Comp.Smo F C := by
  refine ⟨wt_of_iterated (hSmooth 0) hZero, ?_⟩
  intro z z'
  apply wt_of_iterated ((hSmooth z).sub (hSmooth z'))
  intro j hj x
  have eq : (fun x => F z x - F z' x) = fun x => ∫ t in z'..z, G t x := by
    funext x
    exact (integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv x t)
      ((hContinuous x).intervalIntegrable _ _)).symm
  rw [eq]
  have h := norm_iteratedFDeriv_interval_le (fun x t => G t x) 3 z' z
    (fun x => C / (1 + ‖x‖ ^ 2))
    (fun x => div_le_self hC (by nlinarith [sq_nonneg ‖x‖])) hG
    (fun x j hj => hMeas x j hj z' z) (fun x t _ j hj => hBounds x t j hj) x j hj
  simpa only [div_mul_eq_mul_div] using h

end Nonlinear
