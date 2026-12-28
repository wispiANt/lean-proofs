module

public import Joined.MatchingJointOrderMean
public import Joined.PairRoundingExperiment
public import Joined.PrivateProjectionEnergy

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 600000 in
/-- In the actual coupled cutoff experiment the phase of the linear
increment depends only on the two original central slices, with the
same label swaps used for both the sequence and the linear score. -/
theorem pair_rounding_linear_phase_exact {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hK : b.K ≤ b.m) (hg : b.g ≤ b.N) (c : Fin a.n → ℝ) (S : ℝ) :
    let p := 1/(((4 : ℕ) : ℝ)*S^2)
    let Z (o : ChainOrders b) := score c ((chainOfOrders o).row 0)
    (∑ x : PairRoundingOutcome b f.count, (pairRoundingOutcomeWeight f p x : ℂ)*
      roundingPhase (Z (pairRoundingRelabel x.1 x.2.2.1)-Z x.1)) =
    matchingMeanLinearPhase (k := b.K) (fun x => c (rankPairInside b hm x)) S*
    matchingMeanLinearPhase (k := b.g) (fun y => c (rankPairOutside b hm y)) S := by
  classical
  intro p Z
  let O := ChainOrders b
  let n := (Fintype.card O : ℝ)
  let I (x : Fin b.m) := c (rankPairInside b hm x)
  let J (y : Fin b.N) := c (rankPairOutside b hm y)
  let X (o : Equiv.Perm (Fin b.m)) : SlicePoint b.m b.K :=
    ⟨orderedPrefix o b.K,mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card o hK⟩⟩
  let Y (o : Equiv.Perm (Fin b.N)) : SlicePoint b.N b.g :=
    ⟨orderedPrefix o b.g,mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card o hg⟩⟩
  have hZ (o : O) : Z o = score I (X o.1).val+score J (Y o.2).val := by
    unfold Z
    rw [chain_row_as_rank_pair hm]
    simpa only [Int.add_zero,Int.sub_zero,Int.toNat_natCast] using
      central_score_part_sum hm c (orderedPrefix o.1 b.K) (orderedPrefix o.2 b.g)
  let W (π σ : O) := matchingLabelWeight p π.1 σ.1*matchingLabelWeight p π.2 σ.2
  let Φ (o σ : O) := roundingPhase (Z (pairRoundingRelabel o σ)-Z o)
  let E (o π : O) := matchingLinearPhase I S π.1 (X o.1)*matchingLinearPhase J S π.2 (Y o.2)
  have hΦ (o π : O) : (∑ σ : O, (W π σ : ℂ)*Φ o σ) = E o π := by
    unfold W Φ E pairRoundingRelabel
    rw [Fintype.sum_prod_type (α₁ := Equiv.Perm (Fin b.m)) (α₂ := Equiv.Perm (Fin b.N))]
    simp only [hZ,Prod.fst,Prod.snd]
    have H := matching_joint_label_phase I J S π.1 o.1 π.2 o.2 (X o.1) (Y o.2) rfl rfl
    dsimp only at H
    convert H using 4
    congr 1
    dsimp only [X,Y]
    ring
  have hF (o π σ : O) (u : Fin f.count) :
      (pairRoundingOutcomeWeight f p (o,π,σ,u) : ℂ)*Φ o σ =
      ((f.weight u : ℂ)/(n : ℂ)^2)*((W π σ : ℂ)*Φ o σ) := by
    unfold pairRoundingOutcomeWeight W n O
    push_cast
    rw [div_div,pow_two]
    ring
  change (∑ x : O × O × O × Fin f.count,
    (pairRoundingOutcomeWeight f p x : ℂ)*Φ x.1 x.2.2.1) = _
  rw [Fintype.sum_prod_type (α₁ := O) (α₂ := O × O × Fin f.count)]
  simp only [Fintype.sum_prod_type (α₁ := O) (α₂ := O × Fin f.count),
    Fintype.sum_prod_type (α₁ := O) (α₂ := Fin f.count), hF]
  have hWeight : ∑ u, (f.weight u : ℂ)/(n : ℂ)^2 = 1/(n : ℂ)^2 := by
    rw [← sum_div,← Complex.ofReal_sum,hf.2.1,Complex.ofReal_one]
  simp only [← sum_mul,hWeight,← mul_sum,hΦ]
  rw [one_div,mul_comm,← div_eq_mul_inv]
  simp only [n,Complex.ofReal_natCast]
  exact matching_joint_order_mean I J S hK hg

end WindowRanks
