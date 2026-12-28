module

public import Joined.Location.EndRankDeviation
public import Joined.Location.EndTailMoments
public import Joined.Location.SuffixRankTail

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The actual left- or right-end rank law supplies all terms in the
trimmed covariance correction. -/
theorem oriented_rank_tail {L d b lo hi : ℕ} (hd : 0 < d) (hdL : d ≤ L)
    (hb : 0 < b) (hbL : b < L) (σ : Bool) :
    let B := if σ then L-b else b
    let s := (d:ℝ)/L*B
    let S := range (d+1)
    let T := Icc lo hi
    let p (j : ℕ) := naturalRankWeight L d b (if σ then d-j else j)
    1 ≤ s →
    (∀ j ∈ S \ T, s^(2/3:ℝ) ≤ |(j:ℝ)-s|) →
    (∑ j ∈ S \ T,p j*|(j:ℝ)-s|)+(∑ j ∈ S \ T,p j)*(∑ j ∈ S,p j*|(j:ℝ)-s|) ≤
      3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ)) := by
  intro B s S T p hs hBand
  let J (X : Row L) := if σ then d-prefixCount b X else prefixCount b X
  let w := s^(2/3:ℝ)
  have hL : 0 < L := hd.trans_le hdL
  have hp (j : ℕ) : 0 ≤ p j := by unfold p naturalRankWeight; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hMass : ∑ j ∈ S,p j = 1 := by
    cases σ
    · exact natural_rank_weight_one hdL
    · exact suffix_rank_weight_one hdL
  have hLaw (a : ℕ → ℝ) :
      smean (univ : Row L) d (fun X => a (J X)) = ∑ j ∈ S,p j*a j := by
    simp only [smean_eq]
    have h : (fun X => a (J X)) = (fun X => a (J X)) := rfl
    change _ = _
    cases σ
    · have h := natural_rank_weighted_mean (d := d) hbL.le a
      simpa only [expectation,slice,card_powersetCard,J,p,S,Bool.false_eq_true,ite_false] using h
    · have h := suffix_rank_weighted_mean (d := d) hbL.le a
      simpa only [expectation,slice,card_powersetCard,J,p,S,ite_true] using h
  have hV : ∑ j ∈ S,p j*((j:ℝ)-s)^2 ≤ s := by
    rw [← hLaw (fun j => ((j:ℝ)-s)^2)]
    cases σ
    · exact prefix_rank_centered_second hL hdL hbL.le
    · simp only [J,ite_true]
      rw [suffix_prefix_rank_moment (d := d) hbL.le (fun j => ((j:ℝ)-s)^2)]
      exact prefix_rank_centered_second hL hdL (Nat.sub_le _ _)
  have hTail : smean (univ : Row L) d (fun X => if w ≤ |(J X:ℝ)-s| then (1:ℝ) else 0) ≤
      2*Real.exp (-(1/4:ℝ)*s^(1/3:ℝ)) := by
    have hw : 0 ≤ w := Real.rpow_nonneg (zero_le_one.trans hs) _
    have hArg : w = s^(2/3:ℝ) := rfl
    have hm : (d:ℝ)*B/L = s := by unfold s; ring
    cases σ
    · have h := prefix_rank_bernstein hd hdL hb hbL w hw
      change smean _ _ (fun X => if w ≤ |(prefixCount b X:ℝ)-(d:ℝ)*b/L| then (1:ℝ) else 0) ≤
        2*Real.exp (-(1/4:ℝ)*min (w^2/((d:ℝ)*b/L)) w) at h
      change (d:ℝ)*b/L = s at hm
      rw [hm,hArg,end_rank_band_exponent s hs] at h
      exact h
    · have h := suffix_rank_bernstein hd hdL hb hbL w hw
      change smean _ _ (fun X => if w ≤ |((d-prefixCount b X:ℕ):ℝ)-(d:ℝ)*(L-b:ℕ)/L| then (1:ℝ) else 0) ≤
        2*Real.exp (-(1/4:ℝ)*min (w^2/((d:ℝ)*(L-b:ℕ)/L)) w) at h
      change (d:ℝ)*(L-b:ℕ)/L = s at hm
      rw [hm,hArg,end_rank_band_exponent s hs] at h
      exact h
  have hSum := hLaw (fun j => if w ≤ |(j:ℝ)-s| then 1 else 0)
  rw [hSum] at hTail
  have hlt : ∑ j ∈ S \ T,p j ≤ ∑ j ∈ S,p j*(if w ≤ |(j:ℝ)-s| then 1 else 0) := by
    rw [← sum_sdiff (filter_subset (fun j => j ∈ T) S)]
    have hEq : S \ S.filter (fun j => j ∈ T) = S \ T := by
      ext j
      simp
      tauto
    rw [hEq]
    have hta : ∑ j ∈ S \ T,p j*(if w ≤ |(j:ℝ)-s| then 1 else 0) = ∑ j ∈ S \ T,p j := by
      exact sum_congr rfl fun j hj => by rw [ite_eq_left (hBand j hj),mul_one]
    rw [hta]
    exact le_add_of_nonneg_right (sum_nonneg fun j hj => mul_nonneg (hp j)
      (by split <;> norm_num))
  exact end_tail_exponential S T p (fun j => (j:ℝ)-s) s hs (fun j _ => hp j) hMass (hlt.trans hTail) hV

end Window.Location
