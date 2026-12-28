module

public import Joined.PairCentralCubicBudget
public import Joined.PairCentralRoundingProjection
public import Joined.PairHiddenTwelfthBudget
public import Joined.PairProjectionCentralProbability
public import Joined.PairRoundingCorollaryTransfer
public import Joined.PairStoppedBoxVariation

@[expose] public section

open Finset Window Filter

namespace WindowRanks

/-- The rounded pair projection follows from the corrected
rounding lemma with the original twelfth moment and gain inputs.
The centered square approximation is derived from the actual
projection field at the private stop. -/
theorem pair_rounding_corollary_of_rounding (c₁ : ℝ) (hc : 0 < c₁)
    (hRounding : Stmt_24_4 c₁) : Stmt_24_5 c₁ := by
  intro D S hD hProj hS hSmall hMom hGain hApprox
  let R i := max (D.M i : ℝ) (S i)
  obtain ⟨hR,hSR,hRect⟩ := pair_rounding_radius D c₁ hc hD S hS hSmall
  obtain ⟨C,hC,hHidden⟩ := pair_hidden_twelfth_budget D c₁ hc hD S hS hMom
  have hDev : ∀ᶠ i in atTop, ∑ j, ((pairRoundingFields D).field i j).deviation
      (Split.pure (D.s.params i) (D.K i)) ≤ C*S i := by
    filter_upwards [hHidden] with i hi
    let b := Split.pure (D.s.params i) (D.K i)
    change (∑ j : Fin (Fintype.card (PairFieldIndex (D.M i))),
      (signedPairRankField (D.tests i) ((Fintype.equivFin (PairFieldIndex (D.M i))).symm j)).deviation b) ≤ _
    rw [Equiv.sum_comp (Fintype.equivFin (PairFieldIndex (D.M i))).symm
      (fun j => (signedPairRankField (D.tests i) j).deviation b)]
    exact hi.1
  have hValid := pair_rounding_fields_valid_of_deviation D c₁ hc hD S R hRect C hC hDev
    (hS.mono fun _ h => zero_le_one.trans h)
  obtain ⟨B,hB,hCub⟩ := pair_central_cubic_budget D c₁ hc hD S R hSR hValid C hC.le
    (hHidden.mono fun _ h => h.2) hMom
  have hVar := pair_stopped_box_variation D c₁ hc hD S R hSR hR
    (hRect.mono fun _ h => h.1) hValid
  have hClose := pair_projection_central_probability D c₁ hc hD S hS hGain hVar
  have hCentral := pair_central_rounding_projection D S hS hD.2.2.2.2 B hB hClose hCub hApprox
  exact pair_rounding_corollary_transfer D c₁ hc hRounding hD hProj S R hSR hR hRect C hC hDev
    hMom hGain hCentral

end WindowRanks
