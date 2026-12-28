module

public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Curved

/-- In the vanishing-scale case of Proposition 64, transfer the curved
comparison's bound on the rank-zero Gaussian term to central absolute
slack using the layer replacement and the uniform Proposition 60. -/
theorem central_slack_bound {κ k ψ T M A C R E F B : ℝ}
    (hκ : 0 < κ) (hk : 0 < k) (hC : 0 ≤ C)
    (curve : ψ - κ * T ≤ R) (lower : -F ≤ ψ) (replace : T - M ≤ E)
    (slack : A ≤ C * (-M / k + B)) :
    A ≤ C * (((R + F) / κ + E) / k + B) := by
  have hT : -T ≤ (R + F) / κ := (le_div_iff₀ hκ).mpr (by linarith)
  have hM : -M ≤ (R + F) / κ + E := by linarith
  exact slack.trans (mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hM hk.le) le_rfl) hC)

end Curved
