module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Tactic

@[expose] public section

open scoped ContDiff

namespace Window.Pairs
noncomputable section

/-- Bounds for a scalar profile lift to the contrast and sum plane
along either contractive coordinate projection. -/
theorem profile_lift_jet_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (n : ℕ) (hf : ContDiff ℝ n f) (x : E) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right hf x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

end
end Window.Pairs
