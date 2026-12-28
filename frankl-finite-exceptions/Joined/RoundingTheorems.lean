module

public import Joined.PairRoundingCorollary
public import Joined.RoundingActualPhaseLimit
public import Joined.RoundingNoiseLimit

@[expose] public section

open Finset Window Filter

namespace WindowRanks

/-- Section 24.4 with the separate unobserved margins at scales K
and g. All probabilities use the original private cutoff law. -/
theorem hidden_field_rounding (c₁ : ℝ) (hc₁ : 0 < c₁) : Stmt_24_4 c₁ := by
  intro D F S R β hD hF hCenter hSR hSmall hBound hStop _ hApprox hEnergy
  obtain ⟨⟨B,hB,hMoment⟩,hNoise⟩ :=
    rounding_actual_noise_limit D c₁ hc₁ hD F S R β hF hCenter hSR hSmall hBound hApprox hEnergy
  have hPhase := rounding_actual_phase_limit D c₁ hc₁ hD F S R hF hSR hSmall hBound hStop B hB hMoment hNoise
  have hSmallS : LittleO S (fun i => (Split.pure (D.s.params i) (D.K i)).P) := by
    intro ε hε
    filter_upwards [hSR,hSmall ε hε] with i hi hRi
    change |S i| ≤ _
    rw [abs_of_nonneg (zero_le_one.trans hi.1)]
    exact hi.2.trans ((le_abs_self _).trans hRi)
  exact pair_rounding_phase_transfer D c₁ hc₁ hD S (hSR.mono fun _ hi => hi.1) hSmallS
    hCenter hEnergy hPhase

/-- Section 24.5 with the original private twelfth moment and gain
assumptions, using the corrected §24.4 just proved. -/
theorem pair_projection_rounding (c₁ : ℝ) (hc₁ : 0 < c₁) : Stmt_24_5 c₁ := by
  exact pair_rounding_corollary_of_rounding c₁ hc₁ (hidden_field_rounding c₁ hc₁)

end WindowRanks
