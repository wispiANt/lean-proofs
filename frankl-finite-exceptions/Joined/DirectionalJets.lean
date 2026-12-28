module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

open scoped ContDiff

namespace Window.Pairs
noncomputable section

/-- A directional derivative uses one additional spatial derivative.
For the first derivatives in §32.4 this transfers the uniform spatial
integrals of orders one through seven to orders zero through six. -/
theorem directional_jet_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (n : ℕ) (hf : ContDiff ℝ (n+1 : ℕ) f) (x v : E) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n+1) f x‖ := by
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v
  have hL : ‖L‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro g
    simpa only [L, ContinuousLinearMap.apply_apply, mul_comm] using g.le_opNorm v
  have hfd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by exact_mod_cast Nat.le_refl (n+1))
  change ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) x‖ ≤ _
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ f) x‖ :=
      L.norm_iteratedFDeriv_comp_left hfd.contDiffAt le_rfl
    _ ≤ _ := by rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)

end
end Window.Pairs
