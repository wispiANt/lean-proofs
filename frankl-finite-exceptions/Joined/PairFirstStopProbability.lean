module

public import Joined.PairFirstStopWindow

@[expose] public section

open Finset Window Filter
open scoped Topology

namespace WindowRanks

/-- The actual first-stop error converges to zero in finite
probability under the gain and short-cutoff hypotheses. -/
theorem pair_first_stop_probability_limit (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁)
    (hGain : Tendsto (fun i => D.gain i+(D.M i : ℝ)^2/D.K i) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => (D.tests i).average (fun o u =>
      if ε ≤ |((D.tests i).cutoff o u : ℝ)-pairProjectionFieldValue (D.tests i)
        ((chainOfOrders o).row ((D.tests i).cutoff o u))| then (1 : ℝ) else 0)) atTop (𝓝 0) := by
  let R i (o : ChainOrders (Split.pure (D.s.params i) (D.K i))) (u : Fin (D.tests i).count) :=
    |((D.tests i).cutoff o u : ℝ)-pairProjectionFieldValue (D.tests i)
      ((chainOfOrders o).row ((D.tests i).cutoff o u))|
  have hLim : Tendsto (fun i => (D.tests i).average (R i) / ε) atTop (𝓝 0) := by
    simpa only [zero_div] using
      (pair_first_stop_mean_limit D c₁ hc hD hGain).div_const ε
  apply squeeze_zero' _ _ hLim
  · filter_upwards [hD.2.2.2.2] with i hf
    have hNonneg (o : ChainOrders (Split.pure (D.s.params i) (D.K i))) (u : Fin (D.tests i).count) :
        (0 : ℝ) ≤ if ε ≤ R i o u then (1 : ℝ) else 0 := by
      split_ifs <;> norm_num
    unfold PrivateRankTests.average Window.expectation
    exact div_nonneg (sum_nonneg fun o _ => sum_nonneg fun u _ =>
      mul_nonneg (hf.1 u) (hNonneg o u)) (by positivity)
  · filter_upwards [hD.2.2.2.2] with i hf
    let f := D.tests i
    let Ω := ChainOrders (Split.pure (D.s.params i) (D.K i))
    let n := ((univ : Finset Ω).card : ℝ)
    change (∑ o : Ω, ∑ u, f.weight u*(if ε ≤ R i o u then 1 else 0))/n ≤
      ((∑ o : Ω, ∑ u, f.weight u*R i o u)/n)/ε
    calc
      _ ≤ (∑ o : Ω, ∑ u, f.weight u*(R i o u/ε))/n := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply sum_le_sum
        intro o _
        apply sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_left _ (hf.1 u)
        split_ifs with h
        · exact (one_le_div hε).mpr h
        · exact div_nonneg (abs_nonneg _) hε.le
      _ = _ := by
        simp only [← mul_div_assoc,← sum_div,div_div]
        rw [mul_comm ε n]

end WindowRanks
