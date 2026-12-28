module

public import Joined.PairFirstStopProbability
public import Joined.PairProjectionEnergyWindow
public import Joined.PairRoundingTightness
public import Joined.PairRoundingValidity

@[expose] public section

open Finset Window Filter
open scoped Topology

namespace WindowRanks

/-- Applying the corrected rounding implication to the actual pair
projection needs only the hidden deviation and central approximation
bounds beyond the original cutoff and projection hypotheses. -/
theorem pair_rounding_corollary_transfer (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hRounding : Stmt_24_4 c₁)
    (hD : D.Valid c₁) (hProj : D.Projected)
    (S R : ℕ → ℝ) (hS : ∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i)
    (hSmall : LittleO R (fun i => (Split.pure (D.s.params i) (D.K i)).P))
    (hRect : ∀ᶠ i in atTop,
      let b := Split.pure (D.s.params i) (D.K i)
      (D.M i : ℝ) ≤ R i ∧ R i ≤ (b.K : ℝ)/6 ∧ R i ≤ (b.g : ℝ)/6)
    (C : ℝ) (hC : 0 < C)
    (hDev : ∀ᶠ i in atTop, ∑ j, ((pairRoundingFields D).field i j).deviation
      (Split.pure (D.s.params i) (D.K i)) ≤ C*S i)
    (hMom : BigO (fun i => (D.tests i).average (fun o u => |((D.tests i).cutoff o u : ℝ)|^12))
      (fun i => (S i)^12))
    (hGain : Tendsto (fun i => D.gain i + (D.M i : ℝ)^2 / D.K i) atTop (𝓝 0))
    (hApprox : LittleO (fun i => (D.tests i).average (fun o _ =>
      (pairProjectionFieldValue (D.tests i) ((chainOfOrders o).row 0) - D.mean i -
        score (D.coeff i) ((chainOfOrders o).row 0))^2)) (fun i => (S i)^2)) :
    LittleO (fun i => ∑ x, (D.coeff i x - (round (D.coeff i x) : ℤ))^2)
      (fun i => (D.s.params i).r * (S i)^2) := by
  have hS₁ : ∀ᶠ i in atTop, 1 ≤ S i := hS.mono fun _ h => h.1
  have hValid := pair_rounding_fields_valid_of_deviation D c₁ hc hD S R hRect C hC hDev
    (hS₁.mono fun _ hi => zero_le_one.trans hi)
  apply hRounding D (pairRoundingFields D) S R D.mean hD hValid
    (hProj.mono fun _ hi => hi.1) hS hSmall
  · filter_upwards [hRect,hD.2.2.2.2] with i hRi hf
    intro o u
    exact (private_cutoff_abs_bound (D.tests i) hf o u).trans hRi.1
  · intro ε hε
    have H := pair_first_stop_probability_limit D c₁ hc hD hGain ε hε
    apply squeeze_zero' _ _ H
    · filter_upwards [hD.2.2.2.2] with i hf
      unfold PrivateRankTests.average Window.expectation
      exact div_nonneg (sum_nonneg fun o _ => sum_nonneg fun u _ =>
        mul_nonneg (hf.1 u) (by dsimp only; split_ifs <;> norm_num)) (by positivity)
    · filter_upwards [hD.2.2.2.2] with i hf
      simp only [pair_rounding_fields_value]
      unfold PrivateRankTests.average Window.expectation
      exact div_le_div_of_nonneg_right (sum_le_sum fun o _ => sum_le_sum fun u _ =>
        mul_le_mul_of_nonneg_left (by dsimp only; split_ifs <;> first | linarith | norm_num) (hf.1 u)) (by positivity)
  · exact pair_cutoff_tight_of_twelfth_moment D S hS₁ hD.2.2.2.2 hMom
  · simpa only [pair_rounding_fields_value] using hApprox
  · exact pair_projection_coefficient_energy D c₁ hc hD hProj S hS₁ hMom

end WindowRanks
