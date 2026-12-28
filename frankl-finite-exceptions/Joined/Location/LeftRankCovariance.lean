module

public import Joined.Location.EndLikelihoodOrder
public import Joined.Location.EndRankMean
public import Joined.Location.EndTestConstruction
public import Joined.Location.LeftEndGain

@[expose] public section

namespace Window.Location

open Finset

/-- The left-end covariance in increasing-rank orientation is paid
exactly on the finite slice. -/
theorem left_rank_covariance_gain {L d B i h : ℕ} (hBL : B ≤ L) (hi : i ≤ B)
    (hd : d ≤ L-i) (hh : i ≤ h) (f : Test L) (hf : ShiftedTest (d := d) f) :
    let S := range (d+1)
    let p := naturalRankWeight L d B
    let W (k : ℕ) := 1-clampedPrefixMean (d := d) (b := B) f k
    let R (k : ℕ) := -_root_.Location.leftEndLikelihood L B d i (min B k)
    _root_.Location.rankCov S p W R ≤
      expectation (slice L d) (cappedTest (hd.trans (Nat.sub_le _ _)) h f)-
        expectation (slice L d) f := by
  intro S p W R
  let A := initialSegment L B
  let T (k : ℕ) := _root_.Location.leftEndLikelihood L B d i (min B k)
  let g (X : Row L) := T (prefixCount B X)
  have hS : ∀ X : Row L, prefixCount B X ≤ B := by
    intro X
    have h := card_le_card (inter_subset_right (s₁ := X) (s₂ := A))
    simpa only [prefixCount,A,card_initialSegment hBL] using h
  have he (X : Row L) :
      g X = _root_.Location.leftEndLikelihood L A.card d i (X ∩ A).card := by
    simp only [g,T,min_eq_right (hS X),A,card_initialSegment hBL]
    rfl
  have hiL := hi.trans hBL
  have hiA : i ≤ A.card := by simpa only [A,card_initialSegment hBL] using hi
  have hOne : expectation (slice L d) g = 1 := by
    change expectation (slice L d) (fun X => g X) = 1
    simp_rw [he]
    exact left_end_likelihood_mean_one A hiL hiA hd
  have hGain := left_end_covariance_gain A hiL hiA hd hh f hf
  change expectation (slice L d) (fun X => _root_.Location.leftEndLikelihood L A.card d i
      (X ∩ A).card*f X)-expectation (slice L d) f ≤ _ at hGain
  simp_rw [← he] at hGain
  have hMass : ∑ k ∈ S,p k = 1 := natural_rank_weight_one (hd.trans (Nat.sub_le _ _))
  have hR : ∑ k ∈ S,p k*T k = 1 := (natural_rank_weighted_mean (d := d) hBL T).symm.trans hOne
  have hE : expectation (slice L d) f =
      ∑ k ∈ S,p k*clampedPrefixMean (d := d) (b := B) f k := by
    simpa only [one_mul] using natural_rank_mean_multiplier hBL f (fun _ => 1)
  have hET : expectation (slice L d) (fun X => g X*f X) =
      ∑ k ∈ S,p k*(T k*clampedPrefixMean (d := d) (b := B) f k) :=
    natural_rank_mean_multiplier hBL f T
  rw [hE,hET] at hGain
  rw [hE]
  refine le_trans (le_of_eq ?_) hGain
  unfold _root_.Location.rankCov W R
  change (∑ k ∈ S,p k*((1-clampedPrefixMean (d := d) (b := B) f k)*(-T k)))-
    (∑ k ∈ S,p k*(1-clampedPrefixMean (d := d) (b := B) f k))*(∑ k ∈ S,p k*(-T k)) = _
  have hFirst (k : ℕ) : p k*((1-clampedPrefixMean (d := d) (b := B) f k)*(-T k)) =
      p k*(T k*clampedPrefixMean (d := d) (b := B) f k)-p k*T k := by ring
  simp_rw [hFirst]
  simp only [mul_sub,mul_neg,sum_neg_distrib,sum_sub_distrib,mul_one,hMass,hR]
  ring

end Window.Location
