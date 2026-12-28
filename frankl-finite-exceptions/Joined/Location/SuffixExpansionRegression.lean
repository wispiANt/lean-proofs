module

public import Joined.Location.RegressionFinite
public import Joined.Location.RightExtremeRegression
public import Joined.Location.SuffixExpansionGain

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The one-step expansion gain in regression coordinates, with the
fraction of the enlarged suffix retained explicitly. -/
theorem suffix_expansion_regression_gain {L d b : ℕ} (hd₀ : 0 < d) (hd : d < L) (hb : b ≤ L)
    (f : Test L) (hf : ShiftedTest (d := d) f) :
    let p := (d:ℝ)/L
    let A := (initialSegment L b)ᶜ
    ((1-(d:ℝ)/(L+1))/((L-b:ℕ)+1:ℝ))*p*
      (∑ x ∈ A, _root_.Location.regressionCoeff (univ : Row L) d f x) ≤
      √(2*Real.pi)*(expectation (slice (L+1) d) (suffixExpansion b f)-expectation (slice L d) f) := by
  intro p A
  let M : Row L := univ
  let J (X : Row L) := d-prefixCount b X
  let S := range (d+1)
  let Q (j : ℕ) := naturalRankWeight L d b (d-j)
  let W (j : ℕ) := clampedPrefixMean (d := d) (b := b) f (d-j)
  let a := (1-(d:ℝ)/(L+1))/((L-b:ℕ)+1:ℝ)
  have h := suffix_expansion_rank_gain hd.le hb f hf
  change a*_root_.Location.rankCov S Q W (fun j => j) ≤ _ at h
  have hMean : expectation (slice L d) f = ∑ j ∈ S,Q j*W j := by
    simpa only [one_mul] using suffix_rank_test_multiplier (d := d) hb f (fun _ => 1)
  have hRank : expectation (slice L d) (fun X => (J X:ℝ)) = ∑ j ∈ S,Q j*(j:ℝ) :=
    suffix_rank_weighted_mean hb (fun j => j)
  have hTogether : expectation (slice L d) (fun X => f X*(J X:ℝ)) =
      ∑ j ∈ S,Q j*(W j*(j:ℝ)) := by
    have hh := suffix_rank_test_multiplier (d := d) hb f (fun j => (j:ℝ))
    calc
      _ = expectation (slice L d) (fun X => (J X:ℝ)*f X) := by
        simp only [mul_comm (f _)]
      _ = _ := hh.trans (sum_congr rfl fun j _ => by change Q j*((j:ℝ)*W j) = _; ring)
  unfold _root_.Location.rankCov at h
  rw [← hMean,← hRank,← hTogether] at h
  let w (x : Fin L) : ℝ := if x ∈ A then 1 else 0
  have hJD (X : Row L) (hX : X.card = d) : (∑ x ∈ X, w x) = (J X:ℝ) := by
    unfold w J
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,
      show (X ∩ A).card = d-prefixCount b X from suffix_count_inter_compl X hX]
  have hW (g : Test L) : smean M d g = expectation (slice L d) g := by
    simp only [M,smean_eq,expectation,slice,card_powersetCard]
  have hPair := _root_.Location.regression_pairing M d hd₀ (by simpa [M] using hd) f w
  dsimp only at hPair
  have hRewrite : p*(∑ x ∈ A, _root_.Location.regressionCoeff M d f x) =
      √(2*Real.pi)*(expectation (slice L d) (fun X => f X*(J X:ℝ))-
        expectation (slice L d) f*expectation (slice L d) (fun X => (J X:ℝ))) := by
    have hsum : (∑ x ∈ M, _root_.Location.regressionCoeff M d f x*w x) =
        ∑ x ∈ A,_root_.Location.regressionCoeff M d f x := by
      unfold w M
      simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_univ_mem]
    have hSide : smean M d (fun X => f X*∑ x ∈ X,w x) =
        expectation (slice L d) (fun X => f X*(J X:ℝ)) := by
      rw [smean_congr (fun X _ hX => by rw [hJD X hX]),hW]
    have hJMean : ((d:ℝ)/M.card)*(∑ x ∈ M,w x) =
        expectation (slice L d) (fun X => (J X:ℝ)) := by
      have hh := smean_linear (M := M) (k := d) (by simpa [M] using hd.le) w
      rw [smean_congr (fun X _ hX => hJD X hX),hW] at hh
      exact hh.symm
    rw [hSide,hW,hJMean,hsum] at hPair
    simpa only [M,p,card_univ,Fintype.card_fin] using hPair.symm
  change a*p*(∑ x ∈ A, _root_.Location.regressionCoeff M d f x) ≤ _
  rw [mul_assoc]
  rw [hRewrite,show a*(_*_) = √(2*Real.pi)*(a*(expectation (slice L d) (fun X => f X*(J X:ℝ))-
        expectation (slice L d) f*expectation (slice L d) (fun X => (J X:ℝ)))) by ring]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

end Window.Location
