module

public import Joined.FirstStopLabelKernel
public import Joined.HiddenFieldCoordinates
public import Joined.PairRoundingFields
public import Joined.RankLinearTailNorm

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem pair_norm_sum_subtype {ι : Type*} (J : Finset ι) (g : ι → ℝ) :
    (∑ z : J, g z.val) = ∑ z ∈ J, g z := by
  classical
  rw [show (univ : Finset J) = J.attach by ext z; simp, sum_attach]

/-- The two actual signed rank families spend a single uniform
linear tail budget, both for the deviation in the rounding hypotheses
and for the higher moment of the central field. -/
theorem pair_hidden_rank_norm_sum {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (S C : ℝ) (hS : 1 ≤ S) (hC : 0 ≤ C)
    (hT : ∀ j : PairFieldIndex M, let G := signedPairRankField f j
      let z := Sum.elim (fun z => (z.val : ℤ)) (fun z => (z.val : ℤ)) j
      S ≤ |(z : ℝ)| →
        (𝔼 X ∈ G.rows b, |G.test X-G.center|) ≤ C*(S/|(z : ℝ)|)^12) :
    (∑ j : PairFieldIndex M, (signedPairRankField f j).deviation b) ≤
      8*(1+2*(C^(1/3 : ℝ)))*S ∧
    (∑ j : PairFieldIndex M, let G := signedPairRankField f j
      (𝔼 X ∈ G.rows b, |G.test X-G.center|^3)^(1/3 : ℝ)) ≤
      8*(1+2*(C^(1/3 : ℝ)))*S := by
  classical
  let J := Ioc (-(M : ℤ)) (M : ℤ)
  let K := Ioc (-2*(M : ℤ)) (2*(M : ℤ))
  let left (z : ℤ) := pairContainingField f z
  let right (z : ℤ) := pairAvoidingField f z
  let P (F : HiddenField a) := 𝔼 X ∈ F.rows b, |F.test X-F.center|
  have hNorm (G : HiddenField a) (z : ℤ) (hTest : ∀ X, G.test X ∈ Set.Icc 0 1)
      (hCenter : G.center = (if z ≤ 0 then 1 else 0)) :
      P G ∈ Set.Icc 0 1 ∧ G.deviation b ≤ (P G)^(1/3 : ℝ) ∧
        (𝔼 X ∈ G.rows b, |G.test X-G.center|^3)^(1/3 : ℝ) ≤ (P G)^(1/3 : ℝ) := by
    have hPt (X : Row a.n) : |G.test X-G.center| ≤ 1 := by
      by_cases hz : z ≤ 0
      · rw [hCenter,if_pos hz,abs_of_nonpos (sub_nonpos.mpr (hTest X).2)]
        linarith only [(hTest X).1]
      · simpa only [hCenter,if_neg hz,sub_zero,abs_of_nonneg (hTest X).1] using (hTest X).2
    refine ⟨⟨expect_nonneg (fun _ _ => abs_nonneg _),?_⟩,?_⟩
    · by_cases hV : (G.rows b).Nonempty
      · exact (expect_le_expect (fun X _ => hPt X)).trans_eq (expect_const hV _)
      · simp [P,not_nonempty_iff_eq_empty.mp hV]
    · have H := rank_linear_tail_bounds_two_norms (G.rows b) G.test (fun X _ => hTest X) z
      unfold HiddenField.deviation Window.expectation
      rw [← expect_eq_sum_div_card]
      simpa only [P,hCenter] using H
  have hL (z : ℤ) := hNorm (left z) z (frozen_aggregate_trial_probability f hf z) rfl
  have hR (z : ℤ) := hNorm (right z) z (private_rank_mean_mem_unit f hf z) rfl
  have hR' (z : J) : let G := signedPairRankField f (Sum.inr z)
      P G = P (right z) ∧ G.deviation b = (right z).deviation b ∧
        (𝔼 X ∈ G.rows b, |G.test X-G.center|^3) =
          (𝔼 X ∈ (right z).rows b, |(right z).test X-(right z).center|^3) := by
    dsimp only [P,signedPairRankField,Sum.elim_inr,right,pairAvoidingField]
    constructor
    · exact expect_congr rfl (fun X _ => by rw [neg_sub_neg,abs_sub_comm])
    constructor
    · unfold HiddenField.deviation
      congr 1
      unfold Window.expectation
      congr 1
      apply sum_congr rfl
      intro X _
      dsimp only
      ring
    · exact expect_congr rfl (fun X _ => by rw [neg_sub_neg,abs_sub_comm])
  have hSmallL (z : ℤ) (hz : z ∈ K) (hZ : S ≤ |(z : ℝ)|) :
      P (left z) ≤ C*(S/|(z : ℝ)|)^12 := hT (Sum.inl ⟨z,hz⟩) hZ
  have hSmallR (z : ℤ) (hz : z ∈ J) (hZ : S ≤ |(z : ℝ)|) :
      P (right z) ≤ C*(S/|(z : ℝ)|)^12 := by
    rw [← (hR' ⟨z,hz⟩).1]
    exact hT (Sum.inr ⟨z,hz⟩) hZ
  have hSumL := rank_linear_tail_norm_sum K (2*M)
    (by intro z hz; exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Ioc.mp hz).1.le,
      by exact_mod_cast (mem_Ioc.mp hz).2⟩)
    (fun z => P (left z)) S C hS hC (fun z _ => (hL z).1) hSmallL
  have hSumR := rank_linear_tail_norm_sum J M (Ioc_subset_Icc_self)
    (fun z => P (right z)) S C hS hC (fun z _ => (hR z).1) hSmallR
  constructor
  · rw [Fintype.sum_sum_type]
    have hLeft : (∑ z : K, (signedPairRankField f (Sum.inl z)).deviation b) ≤
        4*(1+2*C^(1/3 : ℝ))*S :=
      (sum_le_sum (fun (z : K) _ => (hL z).2.1)).trans ((pair_norm_sum_subtype K (fun z => P (left z)^(1/3 : ℝ))).le.trans hSumL)
    have hRight : (∑ z : J, (signedPairRankField f (Sum.inr z)).deviation b) ≤
        4*(1+2*C^(1/3 : ℝ))*S :=
      (sum_le_sum (fun (z : J) _ => ((hR' z).2.1.le).trans (hR z).2.1)).trans ((pair_norm_sum_subtype J (fun z => P (right z)^(1/3 : ℝ))).le.trans hSumR)
    exact (add_le_add hLeft hRight).trans_eq (by ring)
  · rw [Fintype.sum_sum_type]
    have hLeft : (∑ z : K, let G := signedPairRankField f (Sum.inl z)
        (𝔼 X ∈ G.rows b, |G.test X-G.center|^3)^(1/3 : ℝ)) ≤
        4*(1+2*C^(1/3 : ℝ))*S :=
      (sum_le_sum (fun (z : K) _ => (hL z).2.2)).trans ((pair_norm_sum_subtype K (fun z => P (left z)^(1/3 : ℝ))).le.trans hSumL)
    have hRight : (∑ z : J, let G := signedPairRankField f (Sum.inr z)
        (𝔼 X ∈ G.rows b, |G.test X-G.center|^3)^(1/3 : ℝ)) ≤
        4*(1+2*C^(1/3 : ℝ))*S :=
      (sum_le_sum (fun (z : J) _ => (congrArg (fun v : ℝ => v^(1/3 : ℝ)) (hR' z).2.2).le.trans
        (hR z).2.2)).trans ((pair_norm_sum_subtype J (fun z => P (right z)^(1/3 : ℝ))).le.trans hSumR)
    exact (add_le_add hLeft hRight).trans_eq (by ring)

end WindowRanks
