module

public import Joined.Location.ExtremeRankPayment
public import Joined.Location.SuffixExtremeMoment

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The right extreme interval has the same power bound, with the
likelihood cost paid on both feasible and surplus ranks. -/
theorem right_extreme_end_gain {L d b i h : ℕ} (hb : b < L) (hd : d ≤ L)
    (hi : 0 < i) (hh : i ≤ h)
    (f : Test L) (hf : ShiftedTest (d := d) f)
    (hμ : (d:ℝ)/L*(L-b:ℕ) < 1)
    (hR₀ : (1:ℝ)/2 ≤ _root_.Location.rightEndLikelihood L (L-b) d i 0) :
    let B := L-b
    let μ := (d:ℝ)/L*B
    let V := μ*(1-(B:ℝ)/L)
    let Y := expectation (slice L d) (cappedTest hd h f)-expectation (slice L d) f
    |smean (univ : Row L) d (fun X => f X*(((d-prefixCount b X:ℕ):ℝ)-μ))| ≤
      (Y/(naturalRankWeight L d b d*((i:ℝ)/(2*B))))^(5/6:ℝ)*(momC 6*(V^3+V))^(1/6:ℝ) := by
  intro B μ V Y
  let S := range (d+1)
  let p (j : ℕ) := naturalRankWeight L d b (d-j)
  let J (X : Row L) := d-prefixCount b X
  let W (j : ℕ) := clampedPrefixMean (d := d) (b := b) f (d-j)
  let R (j : ℕ) := _root_.Location.rightEndLikelihood L B d i (min B j)
  have hL : 0 < L := Nat.zero_le b |>.trans_lt hb
  have hB : 0 < B := Nat.sub_pos_of_lt hb
  have hd' : d ≤ (univ : Row L).card := by simpa using hd
  have hs (g : Test L) : smean (univ : Row L) d g = expectation (slice L d) g := by
    rw [smean_eq]
    simp only [expectation,slice,card_powersetCard]
  have hW : Monotone W := fun a b hab => clamped_prefix_mean_antitone hb.le hd f hf (by omega)
  have hW₀ (k : ℕ) : 0 ≤ W k ∧ W k ≤ 1 := clamped_prefix_mean_range f hf (d-k)
  have hR : Monotone R := _root_.Location.right_likelihood_monotone L B d i
  have hPay := right_rank_covariance_gain hd hb.le hh f hf
  change _root_.Location.rankCov S p W R ≤ Y at hPay
  have hJ : ∀ a : ℕ → ℝ, smean (univ : Row L) d (fun X => a (J X)) = ∑ j ∈ S,p j*a j := by
    intro a
    rw [hs]
    exact suffix_rank_weighted_mean hb.le a
  have hMean : smean (univ : Row L) d (fun X => (J X:ℝ)) = μ := suffix_rank_mean hL hd hb.le
  have hp (j : ℕ) : 0 ≤ p j := by unfold p naturalRankWeight; positivity
  have hMass : ∑ j ∈ S,p j = 1 := suffix_rank_weight_one hd
  have hz : 0 < p 0 := lt_of_lt_of_le (sub_pos.mpr hμ) (by
    simpa only [p,Nat.sub_zero] using suffix_rank_zero_mass hL hd hb.le)
  have hJump (j : ℕ) (_ : j ∈ S) (hj : 0 < j) :
      (i:ℝ)/(2*B) ≤ R j-R 0 := by
    have hu := _root_.Location.right_end_likelihood_atom_jump L B d i hB hR₀
      (min B j) (lt_min hB hj) (min_le_left _ _)
    simpa only [R,_root_.min_zero] using hu
  have hY : 0 ≤ Y := by
    have hPairs := _root_.Location.rankPairSum_end_gain S ∅ p W R 0 (fun j _ => hp j) hW hR
      (by simp)
    rw [zero_mul,_root_.Location.rankPairSum_eq_covariance _ _ _ _ hMass] at hPairs
    change 0 ≤ 2*_root_.Location.rankCov S p W R at hPairs
    exact (show 0 ≤ _root_.Location.rankCov S p W R by linarith only [hPairs]).trans hPay
  have h := _root_.Location.extreme_rank_payment (univ : Row L) d hd' J S p W R μ
    (momC 6*(V^3+V)) Y ((i:ℝ)/(2*B)) (mem_range.mpr (Nat.succ_pos _)) (fun j _ => hp j) hMass hz
    (by positivity) hY hJ hMean hW hW₀ hR hJump (suffix_rank_sixth_moment hL hd hb.le) hPay
  have he : smean (univ : Row L) d (fun X => W (J X)*((J X:ℝ)-μ)) =
      smean (univ : Row L) d (fun X => f X*((J X:ℝ)-μ)) := by
    rw [hJ (fun j => W j*((j:ℝ)-μ)),hs]
    have hF := natural_rank_mean_multiplier (d := d) hb.le f (fun j => ((d-j:ℕ):ℝ)-μ)
    have hF' : expectation (slice L d) (fun X => f X*((J X:ℝ)-μ)) =
        ∑ j ∈ S,naturalRankWeight L d b j*(((d-j:ℕ):ℝ)-μ)*clampedPrefixMean (d := d) (b := b) f j := by
      simp only [J,mul_comm (f _)]
      rw [hF]
      exact sum_congr rfl fun j _ => by ring
    rw [hF']
    change _ = ∑ j ∈ range (d+1), naturalRankWeight L d b j*(((d-j:ℕ):ℝ)-μ)*
      clampedPrefixMean (d := d) (b := b) f j
    rw [← sum_range_reflect (fun j => naturalRankWeight L d b j*(((d-j:ℕ):ℝ)-μ)*
      clampedPrefixMean (d := d) (b := b) f j) (d+1)]
    apply sum_congr rfl
    intro j hj
    have hD := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show d+1-1-j = d-j by omega, Nat.sub_sub_self hD]
    unfold p W
    ring
  rw [he] at h
  simpa only [p,Nat.sub_zero] using h

end Window.Location
