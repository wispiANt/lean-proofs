module

public import Joined.Location.EndSpendCovariance
public import Joined.Location.OrientedEndRegression

@[expose] public section

namespace Window.Location

open Finset

/-- The central slope lower bound can be paid by the end test itself,
leaving the remainder of the cap available to the weighted path. -/
theorem oriented_end_spend {L d b i lo hi : ℕ} (hd : 0 < d) (hdL : d < L)
    (hb : 0 < b) (hbL : b < L) (hd' : d ≤ L-i) (hDense : 4*d ≤ L)
    (σ : Bool) (f : Test L) (hf : ShiftedTest (d := d) f) :
    let B := if σ then L-b else b
    let s := (d:ℝ)/L*B
    let F := if σ then rightEndTest i d hdL.le f else leftEndTest (initialSegment L b) (L-i) d f
    1 ≤ s → 2*i ≤ B → hi ≤ B-i →
    (∀ k, lo ≤ k → k < hi →
      4*(i:ℝ)*|(k:ℝ)-s|/B+8*((d:ℝ)/L)*(i:ℝ)^2/B ≤ 1/2) →
    (∀ k, lo ≤ k → k < hi → 4*k ≤ B) →
    (∀ j ∈ range (d+1) \ Icc lo hi, s^(2/3:ℝ) ≤ |(j:ℝ)-s|) →
    (i:ℝ)/(2*B)*(|endCountCovariance d B σ f|-3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ))) ≤
      expectation (slice L d) F-expectation (slice L d) f := by
  intro B s F hs hiB hhi hSmall hk₄ hTail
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
  have hPay : a*(_root_.Location.rankCov S p W (fun j => j)-G) ≤
      expectation (slice L d) F-expectation (slice L d) f := by
    cases σ
    · have hiB' : 2*i ≤ b := hiB
      exact hCov.1.trans_eq (left_rank_covariance_exact_gain hbL.le (by omega : i ≤ b) hd' f)
    · exact hCov.2.trans (right_rank_covariance_spent_gain hdL.le hbL.le f hf)
  have hBound : G ≤ 3*√s*Real.exp (-(1/8:ℝ)*s^(1/3:ℝ)) :=
    oriented_rank_tail hd hdL.le hb hbL σ hs hTail
  have hCov' : _root_.Location.rankCov S p W (fun j => j) = |endCountCovariance d B σ f| :=
    oriented_rank_covariance_abs_end_count hd hdL hbL.le f hf σ
  rw [hCov'] at hPay
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hBound _) (by positivity)).trans hPay

end Window.Location
