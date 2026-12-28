module

public import Joined.Location.EndProjectionBounds
public import Joined.Location.OrientedRankTail
public import Joined.Location.RankCovarianceBridge

@[expose] public section

namespace Window.Location

open Finset LastTools

set_option maxHeartbeats 600000 in
/-- The central likelihood slope and the Bernstein tail give the
regression bound on either of the growing clipping intervals. -/
theorem oriented_end_regression {L d b i h lo hi : ℕ} (hd : 0 < d) (hdL : d < L)
    (hb : 0 < b) (hbL : b < L) (hi₀ : 0 < i) (hiH : i ≤ h)
    (hd' : d ≤ L-i) (hDense : 4*d ≤ L) (σ : Bool)
    (f : Test L) (hf : ShiftedTest (d := d) f) (cell : Fin L → ℕ)
    (hCell : ∀ x y : Fin L, cell x = cell y →
      (x ∈ initialSegment L b ↔ y ∈ initialSegment L b)) :
    let A := if σ then (initialSegment L b)ᶜ else initialSegment L b
    let B := if σ then L-b else b
    let s := (d:ℝ)/L*B
    let Y := expectation (slice L d) (cappedTest hdL.le h f)-expectation (slice L d) f
    1 ≤ s → 2*i ≤ B → hi ≤ B-i →
    (∀ k, lo ≤ k → k < hi →
      4*(i:ℝ)*|(k:ℝ)-s|/B+8*((d:ℝ)/L)*(i:ℝ)^2/B ≤ 1/2) →
    (∀ k, lo ≤ k → k < hi → 4*k ≤ B) →
    (∀ j ∈ range (d+1) \ Icc lo hi, s^(2/3:ℝ) ≤ |(j:ℝ)-s|) →
    (i:ℝ)/(2*B)*(s*|(∑ x ∈ A,
      _root_.Location.regressionCoeff (univ : Row L) d (cellAverageTest cell f) x)/B|) ≤
      √(2*Real.pi)*(Y+(i:ℝ)/(2*B)*(3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ)))) := by
  intro A B s Y hs hiB hhi hSmall hk₄ hTail
  let S := range (d+1)
  let C := Icc lo hi
  let R (j : ℕ) := if σ then d-j else j
  let p (j : ℕ) := naturalRankWeight L d b (R j)
  let W (j : ℕ) := if σ then clampedPrefixMean (d := d) (b := b) f (R j)
    else 1-clampedPrefixMean (d := d) (b := b) f (R j)
  let a := (i:ℝ)/(2*B)
  let G := (∑ j ∈ S \ C,p j*|(j:ℝ)-s|)+(∑ j ∈ S \ C,p j)*(∑ j ∈ S,p j*|(j:ℝ)-s|)
  have hB : 0 < B := by cases σ; exact hb; exact Nat.sub_pos_of_lt hbL
  have hBL : B ≤ L := by cases σ; exact hbL.le; exact Nat.sub_le _ _
  have hCard : A.card = B := by
    cases σ
    · exact card_initialSegment hbL.le
    · simp only [A,B,ite_true,card_compl,Fintype.card_fin,card_initialSegment hbL.le]
  have hA : A.Nonempty := card_pos.mp (hCard.symm ▸ hB)
  have hM : ∑ j ∈ S,p j = 1 := by
    cases σ
    · exact natural_rank_weight_one hdL.le
    · exact suffix_rank_weight_one hdL.le
  have hp (j : ℕ) (_ : j ∈ S) : 0 ≤ p j := by
    unfold p naturalRankWeight
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hW : Monotone W := by
    intro x y hxy
    have h := clamped_prefix_mean_antitone hbL.le hdL.le f hf
    cases σ
    · exact sub_le_sub_left (h hxy) _
    · exact h (Nat.sub_le_sub_left hxy _)
  have hW₀ (j : ℕ) (_ : j ∈ S) : 0 ≤ W j ∧ W j ≤ 1 := by
    cases σ
    · have h := clamped_prefix_mean_range (d := d) (b := b) f hf j
      change 0 ≤ 1-clampedPrefixMean f j ∧ 1-clampedPrefixMean f j ≤ 1
      exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    · exact clamped_prefix_mean_range f hf (d-j)
  have hCov :=
    _root_.Location.end_projection_central hB hBL hiB hDense hhi hSmall hk₄
      S p W s hp hM hW hW₀
  have hPay : a*(_root_.Location.rankCov S p W (fun j => j)-G) ≤ Y := by
    cases σ
    · have hiB' : 2*i ≤ b := hiB
      exact hCov.1.trans (left_rank_covariance_gain hbL.le (by omega : i ≤ b) hd' hiH f hf)
    · exact hCov.2.trans (right_rank_covariance_gain hdL.le hbL.le hiH f hf)
  have hBound : G ≤ 3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ)) :=
    oriented_rank_tail hd hdL.le hb hbL σ hs hTail
  have hReg := oriented_rank_covariance_bridge hd hdL hbL.le f hf σ cell hCell hA
  change √(2*Real.pi)*_root_.Location.rankCov S p W (fun j => j) =
      ((d:ℝ)/L)*|(∑ j ∈ A,_root_.Location.regressionCoeff (univ : Row L) d (cellAverageTest cell f) j)| at hReg
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have he : s*|(∑ x ∈ A, _root_.Location.regressionCoeff
      (univ : Row L) d (cellAverageTest cell f) x)/(B:ℝ)| =
      √(2*Real.pi)*_root_.Location.rankCov S p W (fun j => j) := by
    rw [hReg,abs_div,abs_of_pos hBr]
    dsimp only [s]
    rw [mul_assoc, mul_div_cancel₀ _ hBr.ne']
  have ha : 0 ≤ a := by unfold a; positivity
  change a*(s*|(∑ x ∈ A, _root_.Location.regressionCoeff (univ : Row L) d
    (cellAverageTest cell f) x)/(B:ℝ)|) ≤
    √(2*Real.pi)*(Y+a*(3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ))))
  rw [he]
  have hGain := add_le_add hPay (mul_le_mul_of_nonneg_left hBound ha)
  rw [← mul_add, sub_add_cancel] at hGain
  calc
    _ = √(2*Real.pi)*(a*_root_.Location.rankCov S p W (fun j => j)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hGain (Real.sqrt_nonneg _)

end Window.Location
