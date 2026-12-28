module

public import Joined.TrialBlockLaw
public import Joined.TrialPriorMarginal
public import Joined.TripleParentTransport

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_parent_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β) (l h s t : ℤ)
    (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : TrialReadFits A B l h s t)
    (f : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f)
    (w : Finset α → Finset β → ℝ) :
    let Y (i) (p : TrialOrders α β) := (trialFront α (A.card+i)).map p.1.toEmbedding
    let U (i) (p : TrialOrders α β) := (trialFront β (B.card-i)).map p.2.toEmbedding
    (∑ i ∈ Icc l h, 𝔼 p : TrialOrders α β, w (Y i p) (U i p) * trialSigned f i (Y i p) (U i p)) =
      ∑ i ∈ Ioc l h, trialAtRank A B i (fun X V => trialSigned f i X V * w X V) := by
  intro Y U
  unfold TrialReadFits at hfit
  have ha (i) (hi : i ∈ Icc l h) :
      (trialFront α (A.card+i)).card = ((A.card:ℤ)+i).toNat := by
    rw [mem_Icc] at hi
    exact trialPrefix_card _ _ (by omega)
  have hb (i) (hi : i ∈ Icc l h) :
      (trialFront β (B.card-i)).card = ((B.card:ℤ)-i).toNat := by
    rw [mem_Icc] at hi
    exact trialPrefix_card _ _ (by omega)
  have hlh := hl.trans hh
  have hl' := left_mem_Icc.mpr hlh
  have he (p : TrialOrders α β) : trialSigned f l (Y l p) (U l p) = 0 := by
    have ht := hf.1 (Y l p) (U l p)
      (by unfold Y; rw [card_map,ha l hl']; omega)
      (by unfold U; rw [card_map,hb l hl']; omega)
    simp [trialSigned,ht,baseline,hl]
  rw [show Icc l h = insert l (Ioc l h) by ext; simp; omega,sum_insert (by simp)]
  simp only [he,mul_zero,expect_const univ_nonempty,zero_add]
  apply sum_congr rfl
  intro i hi
  have hi' := Ioc_subset_Icc_self hi
  have law (X : Finset α) (U : Finset β) (g : Finset α → Finset β → ℝ) :
      (𝔼 p : TrialOrders α β, g (X.map p.1.toEmbedding) (U.map p.2.toEmbedding)) =
        𝔼 Y ∈ (univ : Finset α).powersetCard X.card,
        𝔼 V ∈ (univ : Finset β).powersetCard U.card, g Y V := by
    rw [← univ_product_univ,expect_product]
    simp_rw [trial_permutation_slice U]
    exact trial_permutation_slice X (fun Y => 𝔼 V ∈ (univ : Finset β).powersetCard U.card, g Y V)
  have H := law (trialFront α (A.card+i)) (trialFront β (B.card-i))
    (fun X V => trialSigned f i X V * w X V)
  rw [ha i hi',hb i hi'] at H
  simp_rw [mul_comm (w _ _)]
  exact H

end Window.Pairs
