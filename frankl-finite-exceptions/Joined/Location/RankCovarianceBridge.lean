module

public import Joined.Location.EndCovariance
public import Joined.Location.EndRankEmbedding
public import Joined.Location.LeftRankCovariance
public import Joined.Location.RightRankCovariance
public import Joined.Location.SuffixExpansionRegression

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The orientation on a fixed strip gives the absolute end-count covariance. -/
theorem oriented_rank_covariance_abs_end_count {L d b : ℕ} (hd : 0 < d) (hdL : d < L)
    (hb : b ≤ L) (f : Test L) (hf : ShiftedTest (d := d) f) (σ : Bool) :
    let R (j : ℕ) := if σ then d-j else j
    let Q (j : ℕ) := naturalRankWeight L d b (R j)
    let W (j : ℕ) := if σ then clampedPrefixMean (d := d) (b := b) f (R j)
      else 1-clampedPrefixMean (d := d) (b := b) f (R j)
    let S := range (d+1)
    _root_.Location.rankCov S Q W (fun j => j) =
      |endCountCovariance d (if σ then L-b else b) σ f| := by
  intro R Q W S
  let A := if σ then (initialSegment L b)ᶜ else initialSegment L b
  let J (X : Row L) := (X ∩ A).card
  have hs (g : Test L) : smean (univ : Row L) d g = expectation (slice L d) g := by
    simp only [smean_eq,expectation,slice,card_powersetCard]
  have hMono : Monotone W := by
    intro i j hij
    cases σ
    · exact sub_le_sub_left (clamped_prefix_mean_antitone hb hdL.le f hf hij) _
    · exact clamped_prefix_mean_antitone hb hdL.le f hf (by unfold R; simp only [ite_true]; omega)
  have hQ (j : ℕ) : 0 ≤ Q j := by unfold Q naturalRankWeight; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hTotal : ∑ j ∈ S,Q j = 1 := by
    cases σ
    · exact natural_rank_weight_one hdL.le
    · exact suffix_rank_weight_one hdL.le
  have hPos : 0 ≤ _root_.Location.rankCov S Q W (fun j => j) := by
    have h := _root_.Location.rankPairSum_end_gain S ∅ Q W (fun j => (j:ℝ)) 0
      (fun j _ => hQ j) hMono (fun x y h => by change (x:ℝ) ≤ y; exact_mod_cast h) (by simp)
    rw [zero_mul,_root_.Location.rankPairSum_eq_covariance _ _ _ _ hTotal] at h
    change 0 ≤ 2*_root_.Location.rankCov S Q W (fun j => j) at h
    linarith only [h]
  let C := smean (univ : Row L) d (fun X => f X*(J X:ℝ))-
    smean (univ : Row L) d f*((d:ℝ)/L*A.card)
  have hJ (X : Row L) (hX : X.card = d) : J X = R (prefixCount b X) := by
    cases σ
    · rfl
    · exact suffix_count_inter_compl X hX
  have hA_mean : smean (univ : Row L) d (fun X => (J X:ℝ)) = (d:ℝ)/L*A.card := by
    rw [smean_congr (fun X _ hX => congrArg (fun j : ℕ => (j:ℝ)) (hJ X hX))]
    cases σ
    · simp only [A,Bool.false_eq_true,ite_false,R,card_initialSegment hb]
      exact prefix_rank_mean (hd.trans hdL) hdL.le hb
    · simp only [A,ite_true,R,card_compl,Fintype.card_fin,card_initialSegment hb]
      exact suffix_rank_mean (hd.trans hdL) hdL.le hb
  let U j := clampedPrefixMean (d := d) (b := b) f (R j)
  have hLaw (a : ℕ → ℝ) :
      smean (univ : Row L) d (fun X => a (J X)) = ∑ j ∈ S,Q j*a j := by
    rw [smean_congr (fun X _ hX => congrArg a (hJ X hX)),hs]
    cases σ
    · exact natural_rank_weighted_mean hb a
    · exact suffix_rank_weighted_mean hb a
  have hMult (a : ℕ → ℝ) :
      smean (univ : Row L) d (fun X => a (J X)*f X) = ∑ j ∈ S,Q j*(a j*U j) := by
    rw [smean_congr (fun X _ hX => by rw [hJ X hX]),hs]
    cases σ
    · exact natural_rank_mean_multiplier hb f a
    · exact suffix_rank_test_multiplier hb f a
  have hRank (a : ℕ → ℝ) : ∑ j ∈ S,Q j*a j = smean (univ : Row L) d (fun X => a (J X)) :=
    (hLaw a).symm
  have hCE : _root_.Location.rankCov S Q U (fun j => j) = C := by
    have h₁ := hMult (fun j => (j:ℝ))
    have h₂ := hMult (fun _ => 1)
    unfold _root_.Location.rankCov C
    simp only [one_mul] at h₂
    rw [hRank (fun j => j),hA_mean,← h₂]
    calc
      _ = (∑ j ∈ S,Q j*((j:ℝ)*U j))-
          smean (univ : Row L) d f*((d:ℝ)/L*A.card) := by
        congr 1
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [← h₁]; congr 2; funext X; ring
  have hAbs : _root_.Location.rankCov S Q W (fun j => j) = |C| := by
    cases σ
    · have he : _root_.Location.rankCov S Q W (fun j => j) = -_root_.Location.rankCov S Q U (fun j => j) := by
        have hh (j : ℕ) : Q j*(W j*(j:ℝ)) = Q j*(j:ℝ)-Q j*(U j*(j:ℝ)) := by
          unfold W U
          simp only [Bool.false_eq_true,ite_false]
          ring
        have hW (j : ℕ) : Q j*W j = Q j-Q j*U j := by unfold W U; simp only [Bool.false_eq_true,ite_false]; ring
        unfold _root_.Location.rankCov
        simp only [hh,hW,sum_sub_distrib,hTotal]
        ring
      rw [hCE] at he
      exact he.trans (abs_of_nonpos (by linarith only [he,hPos])).symm
    · change _root_.Location.rankCov S Q U (fun j => j) = _
      rw [hCE,abs_of_nonneg]
      exact hCE ▸ hPos
  have he (X : Row L) : J X = endCount (if σ then L-b else b) σ X := by
    cases σ
    · rfl
    · simp only [J,A,ite_true,endCount,endSegment,Nat.sub_sub_self hb]
  rw [hAbs]
  unfold C endCountCovariance
  rw [← hA_mean]
  simp only [hs,he]

/-- The increasing orientation at either end turns the signed
rank covariance into the absolute regression average. -/
theorem oriented_rank_covariance_bridge {L d b : ℕ} (hd : 0 < d) (hdL : d < L)
    (hb : b ≤ L) (f : Test L) (hf : ShiftedTest (d := d) f)
    (σ : Bool) (cell : Fin L → ℕ)
    (hEnd : ∀ x y, cell x = cell y →
      (x ∈ initialSegment L b ↔ y ∈ initialSegment L b)) :
    let A := if σ then (initialSegment L b)ᶜ else initialSegment L b
    let R (j : ℕ) := if σ then d-j else j
    let Q (j : ℕ) := naturalRankWeight L d b (R j)
    let W (j : ℕ) := if σ then clampedPrefixMean (d := d) (b := b) f (R j)
      else 1-clampedPrefixMean (d := d) (b := b) f (R j)
    let S := range (d+1)
    A.Nonempty →
    √(2*Real.pi)*_root_.Location.rankCov S Q W (fun j => j) =
      ((d:ℝ)/L)*|(∑ j ∈ A, _root_.Location.regressionCoeff
        (univ : Row L) d (cellAverageTest cell f) j)| := by
  intro A R Q W S hA
  let J (X : Row L) := (X ∩ A).card
  let c := √(2*Real.pi)
  have hc : 0 < c := by unfold c; positivity
  have hC (x y : Fin L) (hxy : cell x = cell y) : x ∈ A ↔ y ∈ A := by
    cases σ
    · exact hEnd x y hxy
    · simpa only [A,ite_true,mem_compl] using not_congr (hEnd x y hxy)
  have hCard : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hc0 := end_covariance_regression hd hdL A hA cell hC f
  dsimp only at hc0
  have hReg : c*(smean (univ : Row L) d (fun X => f X*(J X:ℝ))-
      smean (univ : Row L) d f*((d:ℝ)/L*A.card)) =
      ((d:ℝ)/L)*(∑ j ∈ A, _root_.Location.regressionCoeff
        (univ : Row L) d (cellAverageTest cell f) j) := by
    have hh : ((d:ℝ)/L*A.card)*(∑ j ∈ A, _root_.Location.regressionCoeff
        (univ : Row L) d (cellAverageTest cell f) j)/A.card =
        ((d:ℝ)/L)*(∑ j ∈ A, _root_.Location.regressionCoeff
          (univ : Row L) d (cellAverageTest cell f) j) := by field_simp
    rw [hh] at hc0
    exact hc0
  rw [oriented_rank_covariance_abs_end_count hd hdL hb f hf σ]
  have hJ (X : Row L) : J X = endCount (if σ then L-b else b) σ X := by
    cases σ
    · rfl
    · simp only [J,A,ite_true,endCount,endSegment,Nat.sub_sub_self hb]
  have hCount : (endSegment L (if σ then L-b else b) σ).card = A.card := by
    cases σ
    · rfl
    · simp only [A,ite_true,endSegment,Nat.sub_sub_self hb]
  have hB : (if σ then L-b else b) ≤ L := by cases σ; exact hb; exact Nat.sub_le _ _
  have he := end_count_expectation hdL.le hB σ
  have hBCard := (end_segment_card hB σ).symm.trans hCount
  conv at he => rhs; rw [hBCard]
  simp only [hJ,smean_eq,card_univ,Fintype.card_fin] at hReg
  simp only [expectation,slice,card_powersetCard,card_univ,Fintype.card_fin] at he
  unfold endCountCovariance
  simp only [expectation,slice,card_powersetCard,card_univ,Fintype.card_fin]
  rw [he]
  have hFinal := congrArg abs hReg
  simp only [abs_mul,abs_of_pos hc,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)/L)] at hFinal
  exact hFinal

end Window.Location
