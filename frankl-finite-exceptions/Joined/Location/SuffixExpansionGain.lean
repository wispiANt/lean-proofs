module

public import Joined.Location.ExpansionGain
public import Joined.Location.RightRankCovariance
public import Joined.Location.SuffixSurplus

@[expose] public section

namespace Window.Location

open Finset

/-- With at least one vacant suffix label, the single expansion gives
the exact reweighted contribution for each rank. -/
theorem suffix_expansion_feasible_contribution {M d b j : ℕ} (hd : d ≤ M)
    (hb : b ≤ M) (hj : j ≤ d) (hFit : d-j ≤ M-b) (f : Test M) :
    _root_.Location.rightEndLikelihood M (M-b) d 1 (d-j)*
      (∑ X ∈ naturalRank M d b j, f X)/(M.choose d:ℝ) =
      (∑ Y ∈ naturalRank (M+1) d b j, suffixExpansion b f Y)/((M+1).choose d:ℝ) := by
  have h := suffix_expansion_feasible_rank (d := d) b j (by omega) (by omega) (by omega) f
  change ((M+1-d+j-b:ℕ):ℝ)*(∑ Y ∈ naturalRank (M+1) d b j, suffixExpansion b f Y) =
    ((M+1-b:ℕ):ℝ)*(∑ X ∈ naturalRank M d b j, f X) at h
  rw [right_end_likelihood_zero_count M (M-b) d 1 (d-j) hd hFit]
  simp only [Nat.choose_one_right]
  rw [show M-b+1-(d-j) = M+1-d+j-b by omega, show M-b+1 = M+1-b by omega]
  have h₁ : (M.choose d:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  have h₂ : ((M+1).choose d:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : d ≤ M+1)).ne'
  have h₃ : ((M+1-d+j-b:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show 0 < M+1-d+j-b by omega).ne'
  field_simp
  linear_combination -h

/-- The single suffix expansion pays the full finite end likelihood
covariance using its own conditional law and its own fallback. -/
theorem suffix_expansion_covariance_gain {M d b : ℕ} (hd : d ≤ M) (hb : b ≤ M)
    (f : Test M) (hf : ShiftedTest (d := d) f) :
    let S := range (d+1)
    let p (j : ℕ) := naturalRankWeight M d b (d-j)
    let W (j : ℕ) := clampedPrefixMean (d := d) (b := b) f (d-j)
    let R (j : ℕ) := _root_.Location.rightEndLikelihood M (M-b) d 1 (min (M-b) j)
    _root_.Location.rankCov S p W R ≤
      expectation (slice (M+1) d) (suffixExpansion b f)-expectation (slice M d) f := by
  intro S p W R
  rw [right_covariance_suffix_reindex hb f,_root_.Location.rankCov]
  exact right_covariance_of_rank_comparisons (i := 1) hd hb f hf (suffixExpansion b f)
    (fun j hj hFit => (suffix_expansion_feasible_contribution hd hb hj hFit f).le)
    (fun j hj hFit hSup => suffix_expansion_surplus_rank hd hb hj hFit hSup f hf)

end Window.Location

namespace Window.Location

open Finset

/-- A one-place suffix expansion pays the rank covariance multiplied
by the lower slope of its likelihood. -/
theorem suffix_expansion_rank_gain {M d b : ℕ} (hd : d ≤ M) (hb : b ≤ M)
    (f : Test M) (hf : ShiftedTest (d := d) f) :
    let S := range (d+1)
    let p (j : ℕ) := naturalRankWeight M d b (d-j)
    let W (j : ℕ) := clampedPrefixMean (d := d) (b := b) f (d-j)
    let a := (1-(d:ℝ)/(M+1))/((M-b:ℕ)+1:ℝ)
    a*_root_.Location.rankCov S p W (fun j => j) ≤
      expectation (slice (M+1) d) (suffixExpansion b f)-expectation (slice M d) f := by
  intro S p W a
  let B := M-b
  let C := range (B+1)
  let t := (d:ℝ)/(M+1)
  let R (j : ℕ) := _root_.Location.rightEndLikelihood M B d 1 (min B j)
  have ht : t ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_succ_of_le hd)
  have hp (j : ℕ) : 0 ≤ p j := by unfold p naturalRankWeight; positivity
  have hW : Monotone W := fun x y hxy => clamped_prefix_mean_antitone hb hd f hf (by omega)
  have hR : Monotone R := _root_.Location.right_likelihood_monotone M B d 1
  have hMass : ∑ j ∈ S,p j = 1 := suffix_rank_weight_one hd
  have hR' (j : ℕ) : R j = _root_.Location.singleExpansionLikelihood t B j := by
    unfold R
    rw [right_end_likelihood_zero_count M B d 1 (min B j) hd (min_le_left _ _)]
    simp only [Nat.choose_one_right]
    have hC₂ : ((M+1).choose d:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : d ≤ M+1)).ne'
    have hEq : (M.choose d:ℝ)*(M+1:ℝ) =
        ((M+1).choose d:ℝ)*((M+1:ℝ)-d) := by
      -- The one-zero identity leaves both expressions in the same order.
      have he := congrArg (fun n : ℕ => (n:ℝ)) (_root_.Location.end_choose_zeros (M+1) d 1)
      simp only [Nat.add_sub_cancel,Nat.choose_one_right] at he
      push_cast [Nat.cast_sub (show d ≤ M+1 by omega)] at he
      linarith only [he]
    have hM : (0:ℝ) < (M:ℝ)+1 := by positivity
    have hRatio : (M.choose d:ℝ)/((M+1).choose d:ℝ) = 1-t := by
      unfold t
      field_simp [hM.ne',hC₂]
      linarith only [hEq]
    unfold _root_.Location.singleExpansionLikelihood
    have he : ((B+1-min B j:ℕ):ℝ) = (B:ℝ)+1-min B j := by
      rw [Nat.cast_sub (show min B j ≤ B+1 by omega),Nat.cast_add,Nat.cast_one]
    rw [he]
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show ((B:ℝ)+1)*(M.choose d:ℝ)/(((B:ℝ)+1-min B j)*((M+1).choose d:ℝ)) =
       ((M.choose d:ℝ)/((M+1).choose d:ℝ))*(((B:ℝ)+1)/((B:ℝ)+1-min B j)) by
         rw [div_mul_div_comm]; ring]
    rw [hRatio,mul_div_assoc]
  have hSlope (x : ℕ) (_hx : x ∈ C) (y : ℕ) (hy : y ∈ C) (hxy : x ≤ y) :
      a*((y:ℝ)-x) ≤ R y-R x := by
    rw [hR' y,hR' x]
    exact _root_.Location.single_expansion_slope t B x y ht hxy
      (Nat.lt_succ_iff.mp (mem_range.mp hy))
  have hZero (j : ℕ) (hj : j ∈ S) (hjC : j ∉ C) : p j = 0 := by
    have hjd := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hB : B < j := by have := not_lt.mp (fun h => hjC (mem_range.mpr h)); omega
    have h : M-b < d-(d-j) := by unfold B at hB; omega
    simp [p,naturalRankWeight,natural_rank_impossible hb h]
  have hPair := _root_.Location.rankPairSum_end_gain S C p W R a
    (fun j _ => hp j) hW hR hSlope
  have hTail : (∑ i ∈ S, ∑ j ∈ S, if i ∈ C ∧ j ∈ C then (0:ℝ) else
      p i*p j*(W i-W j)*((i:ℝ)-j)) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    by_cases hi' : i ∈ C <;> by_cases hj' : j ∈ C <;>
      simp [hi',hj',hZero i hi,hZero j hj]
  rw [hTail,sub_zero,_root_.Location.rankPairSum_eq_covariance _ _ _ _ hMass,
    _root_.Location.rankPairSum_eq_covariance _ _ _ _ hMass] at hPair
  have hP : a*(2*_root_.Location.rankCov S p W (fun j => j)) ≤
      2*_root_.Location.rankCov S p W R := hPair
  exact (show a*_root_.Location.rankCov S p W (fun j => j) ≤ _root_.Location.rankCov S p W R by
    linarith only [hP]).trans (suffix_expansion_covariance_gain hd hb f hf)

end Window.Location
