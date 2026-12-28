module

public import Joined.PairFirstStopApproximation

@[expose] public section

open Finset Window Filter
open scoped Topology

namespace WindowRanks

/-- The first-stop approximation holds eventually under the original
short-cutoff assumptions. -/
theorem pair_first_stop_approximation_window (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) :
    ∀ᶠ i in atTop,
      (D.tests i).average (fun o u =>
        |((D.tests i).cutoff o u : ℝ)-pairProjectionFieldValue (D.tests i)
          ((chainOfOrders o).row ((D.tests i).cutoff o u))|) ≤
      4*D.gain i+32*(D.M i : ℝ)^2/D.K i := by
  filter_upwards [pair_window_room D c₁ hc hD 6,hD.2.1,hD.2.2.2.2] with i hRoom hw hf
  let f := D.tests i
  have hcount : 0 < f.count := by
    by_contra! hn
    have he : f.count = 0 := by omega
    have hEmpty : (univ : Finset (Fin f.count)) = ∅ := by
      rw [← card_eq_zero,card_univ,Fintype.card_fin,he]
    have hWeight := hf.2.1
    change (∑ u, f.weight u) = 1 at hWeight
    rw [hEmpty,sum_empty] at hWeight
    norm_num at hWeight
  have ht := hf.2.2 ⟨0,hcount⟩
  have hSize : (Split.pure (D.s.params i) (D.K i)).K+
      (Split.pure (D.s.params i) (D.K i)).g = (D.s.params i).d := by
    simp only [Split.pure,Split.g]
    exact Nat.add_sub_of_le hw.1
  obtain ⟨hm,_,_,hKi,hgi,hKM,hgM⟩ := hRoom
  exact pair_first_stop_approximation f hf hm ht.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.1
    hKM hgM hKi hgi hSize

/-- When the gain vanishes, the actual stopped field error converges
to zero in the weighted first moment. -/
theorem pair_first_stop_mean_limit (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁)
    (hGain : Tendsto (fun i => D.gain i+(D.M i : ℝ)^2/D.K i) atTop (𝓝 0)) :
    Tendsto (fun i => (D.tests i).average (fun o u =>
        |((D.tests i).cutoff o u : ℝ)-pairProjectionFieldValue (D.tests i)
          ((chainOfOrders o).row ((D.tests i).cutoff o u))|)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (by simpa using tendsto_const_nhds.mul hGain :
    Tendsto (fun i => 32*(D.gain i+(D.M i : ℝ)^2/D.K i)) atTop (𝓝 0))
  · filter_upwards [hD.2.2.2.2] with i hf
    unfold PrivateRankTests.average Window.expectation
    exact div_nonneg (sum_nonneg fun o _ => sum_nonneg fun u _ =>
      mul_nonneg (hf.1 u) (abs_nonneg _)) (by positivity)
  · filter_upwards [pair_first_stop_approximation_window D c₁ hc hD,hD.2.2.2.2] with i h hf
    refine h.trans ?_
    have hG : 0 ≤ D.gain i := by
      unfold PairCutoffSequence.gain mergerGain
      apply sum_nonneg
      intro z _
      apply div_nonneg _ (by positivity)
      exact sum_nonneg fun A _ =>
        mul_nonneg (frozen_aggregate_trial_probability (D.tests i) hf z A).1
          (sub_nonneg.mpr (frozen_aggregate_trial_probability (D.tests i) hf z A).2)
    rw [mul_add,← mul_div_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 32) hG) (le_refl _)

end WindowRanks
