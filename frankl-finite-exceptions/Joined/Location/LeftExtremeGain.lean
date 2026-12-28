module

public import Joined.Location.ExtremeRankPayment
public import Joined.Location.LeftRankCovariance
public import Joined.Location.PrefixExtremeMoment

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- A small left-end interval obtains the full 5/6 covariance bound
from the capped test's excess mean. -/
theorem left_extreme_end_gain {L d B i h : ℕ} (hB : 0 < B) (hBL : B ≤ L)
    (hi : 0 < i) (hiB : i < B) (hd : d ≤ L-i) (hh : i ≤ h)
    (f : Test L) (hf : ShiftedTest (d := d) f)
    (hμ : (d:ℝ)/L*B < 1) :
    let p := naturalRankWeight L d B
    let μ := (d:ℝ)/L*B
    let V := μ*(1-(B:ℝ)/L)
    let Y := expectation (slice L d) (cappedTest (hd.trans (Nat.sub_le _ _)) h f)-
      expectation (slice L d) f
    |smean (univ : Row L) d (fun X => f X*((prefixCount B X:ℝ)-μ))| ≤
      (Y/(p 0*((i:ℝ)/B)))^(5/6:ℝ)*(momC 6*(V^3+V))^(1/6:ℝ) := by
  intro p μ V Y
  let S := range (d+1)
  let J (X : Row L) := prefixCount B X
  let W (j : ℕ) := 1-clampedPrefixMean (d := d) (b := B) f j
  let R (j : ℕ) := -_root_.Location.leftEndLikelihood L B d i (min B j)
  have hL := hB.trans_le hBL
  have hdL := hd.trans (Nat.sub_le _ _)
  have hd' : d ≤ (univ : Row L).card := by simpa using hdL
  have hs (g : Test L) : smean (univ : Row L) d g = expectation (slice L d) g := by
    rw [smean_eq]
    simp only [expectation,slice,card_powersetCard]
  have hW : Monotone W := fun a b hab => sub_le_sub_left (clamped_prefix_mean_antitone hBL hdL f hf hab) 1
  have hW₀ (k : ℕ) : 0 ≤ W k ∧ W k ≤ 1 := by
    obtain ⟨hl,hu⟩ := clamped_prefix_mean_range (d := d) (b := B) f hf k
    unfold W
    constructor <;> linarith only [hl,hu]
  have hR : Monotone R := fun a b hab => neg_le_neg (_root_.Location.left_likelihood_antitone L B d i hiB.le hab)
  have hPay := left_rank_covariance_gain hBL hiB.le hd hh f hf
  change _root_.Location.rankCov S p W R ≤ Y at hPay
  have hJ : ∀ a : ℕ → ℝ, smean (univ : Row L) d (fun X => a (J X)) = ∑ j ∈ S,p j*a j := by
    intro a
    rw [hs]
    exact natural_rank_weighted_mean hBL a
  have hMean : smean (univ : Row L) d (fun X => (J X:ℝ)) = μ := prefix_rank_mean hL hdL hBL
  have hp j : 0 ≤ p j := by unfold p naturalRankWeight; positivity
  have hMass : ∑ j ∈ S,p j = 1 := natural_rank_weight_one hdL
  have hz : 0 < p 0 := lt_of_lt_of_le (sub_pos.mpr hμ) (prefix_rank_zero_mass hL hdL hBL)
  have hJump (j : ℕ) (_ : j ∈ S) (hj : 0 < j) :
      (i:ℝ)/B ≤ R j-R 0 := by
    have hu := _root_.Location.left_end_likelihood_atom_jump L B d i hiB hd
      (min B j) (lt_min hB hj) (min_le_left _ _)
    simpa only [R,_root_.min_zero,neg_sub_neg] using hu
  have hY : 0 ≤ Y := by
    have hPairs := _root_.Location.rankPairSum_end_gain S ∅ p W R 0 (fun j _ => hp j) hW hR
      (by simp)
    rw [zero_mul,_root_.Location.rankPairSum_eq_covariance _ _ _ _ hMass] at hPairs
    change 0 ≤ 2*_root_.Location.rankCov S p W R at hPairs
    exact le_trans (by change 0 ≤ _root_.Location.rankCov S p W R; linarith only [hPairs]) hPay
  have h := _root_.Location.extreme_rank_payment (univ : Row L) d hd' J S p W R μ
    (momC 6*(V^3+V)) Y ((i:ℝ)/B) (mem_range.mpr (Nat.succ_pos _)) (fun j _ => hp j) hMass hz
    (by positivity) hY hJ hMean hW hW₀ hR hJump (prefix_rank_sixth_moment hL hdL hBL) hPay
  have he : smean (univ : Row L) d (fun X => W (J X)*((J X:ℝ)-μ)) =
      -smean (univ : Row L) d (fun X => f X*((J X:ℝ)-μ)) := by
    have hCent : smean (univ : Row L) d (fun X => (J X:ℝ)-μ) = 0 := by
      rw [smean_sub,smean_const hd',hMean,sub_self]
    rw [hJ (fun j => W j*((j:ℝ)-μ)),hs]
    have hF := natural_rank_mean_multiplier (d := d) hBL f (fun j => (j:ℝ)-μ)
    have hF' : expectation (slice L d) (fun X => f X*((J X:ℝ)-μ)) =
        ∑ j ∈ S,p j*(((j:ℝ)-μ)*clampedPrefixMean (d := d) (b := B) f j) := by
      simp only [J,mul_comm (f _)]
      exact hF
    rw [hF']
    rw [hJ (fun j => (j:ℝ)-μ)] at hCent
    have hPoint (j : ℕ) : p j*(W j*((j:ℝ)-μ)) =
        p j*((j:ℝ)-μ)-p j*(((j:ℝ)-μ)*clampedPrefixMean (d := d) (b := B) f j) := by
      unfold W
      ring
    simp only [hPoint,sum_sub_distrib,hCent,zero_sub]
  rw [he,abs_neg] at h
  exact h

end Window.Location
