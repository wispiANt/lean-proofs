module

public import Joined.Location.EndLikelihoodOrder
public import Joined.Location.EndRankMean
public import Joined.Location.EndTestConstruction
public import Joined.Location.RightEndCovariance

@[expose] public section

namespace Window.Location

open Finset

/-- The suffix count distribution is the reversed prefix count
distribution on the unconditioned slice. -/
theorem suffix_rank_weighted_mean {L d b : ℕ} (hb : b ≤ L) (a : ℕ → ℝ) :
    expectation (slice L d) (fun X => a (d-prefixCount b X)) =
      ∑ j ∈ range (d+1), naturalRankWeight L d b (d-j)*a j := by
  rw [natural_rank_weighted_mean hb (fun j => a (d-j)),
    ← sum_range_reflect (fun j => naturalRankWeight L d b j*a (d-j)) (d+1)]
  apply sum_congr rfl
  intro j hj
  have hjd := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show d+1-1-j = d-j by omega,show d-(d-j) = j by omega]

theorem suffix_rank_weight_one {L d b : ℕ} (hd : d ≤ L) :
    ∑ j ∈ range (d+1), naturalRankWeight L d b (d-j) = 1 := by
  calc
    _ = ∑ j ∈ range (d+1), naturalRankWeight L d b (d+1-1-j) := by
      simp only [Nat.add_sub_cancel]
    _ = _ := (sum_range_reflect (naturalRankWeight L d b) (d+1)).trans
      (natural_rank_weight_one hd)

/-- Identical finite covariance sums before and after reindexing by suffix count. -/
theorem right_covariance_suffix_reindex {L d i b : ℕ} (hb : b ≤ L) (f : Test L) :
    let S := range (d+1)
    let p (j : ℕ) := naturalRankWeight L d b (d-j)
    let W (j : ℕ) := clampedPrefixMean (d := d) (b := b) f (d-j)
    let R (j : ℕ) := _root_.Location.rightEndLikelihood L (L-b) d i (min (L-b) j)
    _root_.Location.rankCov S p W R =
      _root_.Location.rankCov S (naturalRankWeight L d b)
        (fun j => expectation (naturalRank L d b j) f)
        (fun j => _root_.Location.rightEndLikelihood L (L-b) d i (d-j)) := by
  intro S p W R
  let Q := naturalRankWeight L d b
  let U (j : ℕ) := expectation (naturalRank L d b j) f
  let T (j : ℕ) := _root_.Location.rightEndLikelihood L (L-b) d i (d-j)
  have hR (j : ℕ) (hj : (naturalRank L d b j).Nonempty) :
      _root_.Location.rightEndLikelihood L (L-b) d i (min (L-b) (d-j)) = T j := by
    have ht : d-j ≤ L-b := by
      by_contra! h
      rw [natural_rank_impossible hb h] at hj
      simp at hj
    rw [min_eq_right ht]
  have hReindex (g : ℕ → ℝ) :
      (∑ j ∈ S, g j) = ∑ j ∈ S, g (d-j) := by
    change (∑ j ∈ range (d+1), g j) = _
    rw [← sum_range_reflect g (d+1)]
    simp only [Nat.add_sub_cancel,S]
  have hU : ∑ j ∈ S,p j*W j = ∑ j ∈ S,Q j*U j := by
    rw [hReindex (fun j => p j*W j)]
    apply sum_congr rfl
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [p,W,Nat.sub_sub_self hjd]
    by_cases hJ : (naturalRank L d b j).Nonempty
    · rw [clamped_prefix_mean_eq hb f hJ]
    · simp [Q,naturalRankWeight,not_nonempty_iff_eq_empty.mp hJ]
  have hT : ∑ j ∈ S,p j*R j = ∑ j ∈ S,Q j*T j := by
    rw [hReindex (fun j => p j*R j)]
    apply sum_congr rfl
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [p,R,Nat.sub_sub_self hjd]
    by_cases hJ : (naturalRank L d b j).Nonempty
    · rw [hR j hJ]
    · simp [Q,naturalRankWeight,not_nonempty_iff_eq_empty.mp hJ]
  have hUT : ∑ j ∈ S,p j*(W j*R j) = ∑ j ∈ S,Q j*(U j*T j) := by
    rw [hReindex (fun j => p j*(W j*R j))]
    apply sum_congr rfl
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [p,R,W,Nat.sub_sub_self hjd]
    by_cases hJ : (naturalRank L d b j).Nonempty
    · rw [hR j hJ,clamped_prefix_mean_eq hb f hJ]
    · simp [Q,naturalRankWeight,not_nonempty_iff_eq_empty.mp hJ]
  rw [_root_.Location.rankCov,hU,hT,hUT]
  rfl

/-- The full right covariance, reindexed by suffix count and with both
conditional means and likelihoods extended monotonically off support. -/
theorem right_rank_covariance_gain {L d i b h : ℕ} (hd : d ≤ L) (hb : b ≤ L)
    (hi : i ≤ h) (f : Test L) (hf : ShiftedTest (d := d) f) :
    let S := range (d+1)
    let p (j : ℕ) := naturalRankWeight L d b (d-j)
    let W (j : ℕ) := clampedPrefixMean (d := d) (b := b) f (d-j)
    let R (j : ℕ) := _root_.Location.rightEndLikelihood L (L-b) d i (min (L-b) j)
    _root_.Location.rankCov S p W R ≤
      expectation (slice L d) (cappedTest hd h f)-expectation (slice L d) f := by
  intro S p W R
  rw [right_covariance_suffix_reindex hb f]
  exact actual_right_end_covariance_gain hd hb hi f hf

end Window.Location

namespace Window.Location

open Finset

/-- Reweighting a test by a suffix count factors through the same
conditional means used by the right-end covariance. -/
theorem suffix_rank_test_multiplier {L d b : ℕ} (hb : b ≤ L)
    (f : Test L) (a : ℕ → ℝ) :
    expectation (slice L d) (fun X => a (d-prefixCount b X)*f X) =
      ∑ j ∈ range (d+1), naturalRankWeight L d b (d-j)*
        (a j*clampedPrefixMean (d := d) (b := b) f (d-j)) := by
  rw [natural_rank_mean_multiplier (d := d) hb f (fun j => a (d-j)),
    ← sum_range_reflect (fun j => naturalRankWeight L d b j*
      (a (d-j)*clampedPrefixMean (d := d) (b := b) f j)) (d+1)]
  apply sum_congr rfl
  intro j hj
  have hjd := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show d+1-1-j = d-j by omega,show d-(d-j) = j by omega]

end Window.Location
