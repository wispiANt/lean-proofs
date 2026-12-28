module

public import Joined.TrialConditionalSecond
public import Joined.TrialRankTails
public import Joined.TrialSplitProfile
public import Joined.TripleDummyPartner
public import Joined.TripleLayout

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_parent_transport (p : ℝ≥0) (N : ℝ) (hN : 0 ≤ N)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (front : Bool) (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f : ℤ → Finset α → Finset β → Bool) (X : TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P η S R : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hf : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (n₁ n₂ : ℕ) (hfit : TrialReadFits A B l h s t)
    (hr : TrialReads A B front l h s t f X)
    (layout : TripleLayout A C B D l h n₁ n₂ η P) :
    let w (Y U) := N * Real.exp (-((p:ℝ)*(trialPartScore c d P Y U)^2)/2)
    let Z := 2*(p:ℝ)
    let H := N*(1+Z)
    |(∑ i ∈ Ioc l h, trialAtRank A B i (fun Y U => trialSigned f i Y U * w Y U)) -
      (𝔼 Y ∈ (univ : Finset α).powersetCard A.card, 𝔼 U ∈ (univ : Finset β).powersetCard B.card,
        trialConditionalCutoff l h f (fun i => (i:ℝ)) Y U * w Y U)| ≤
      (8*L*H/η + 4*(N*Z)*L^2 + 800*N/η^2 + 10*L*H/η) * (64*R*S^2/P^2) := by
  intro w Z H
  let I := Ioc l h
  let q (i : ℤ) : ℝ := if i = 0 then 1 else min 1 (R*S^4/(i.natAbs:ℝ)^4)
  let E := 8*L*H/η + 4*(N*Z)*L^2 + 800*N/η^2 + 10*L*H/η
  obtain ⟨hq,hm,_⟩ := trial_split_profile (Γ := Unit) (Ω := Unit) S R hS hR
  have hp : 0 < P := by linarith
  have he : 0 ≤ E := by unfold E H Z; positivity
  have hb := (trial_private_rank_budget I I S R (P^2) P q q hS hR (by positivity) hp
    (fun i _ => hq i) (fun i _ => hq i) (fun i _ => hm i) (fun i _ => hm i)).1
  simp only [trialConditionalCutoff,Int.cast_zero,Int.cast_sub,Int.cast_one,
    sub_sub_cancel, mul_one,zero_add,sum_mul,expect_sum_comm]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hb he))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' : i ∈ Icc l h := Ioc_subset_Icc_self hi
  obtain ⟨ha,hb⟩ := layout i hi' 0 (mem_Icc.mpr ⟨hl,hh⟩)
  simp only [add_zero,sub_zero,Int.toNat_natCast] at ha hb
  have ht := triple_observed_axis p 0 N hN (1,0) (0,0) A C B D front l h s t hl hh f X
    c d hc hd L hL hbc hbd P η S R hP hη hS hR hf i hi' n₁ n₂ hfit hr ha hb
  have h₁ := triple_dummy_partner ((A.card:ℤ)+i).toNat C.card ((B.card:ℤ)-i).toNat D.card
    (by unfold TripleBand at ha; omega) (by unfold TripleBand at hb; omega) (trialSigned f i) w
  have h₂ := triple_dummy_partner A.card C.card B.card D.card
    (by unfold TripleBand at ha; omega) (by unfold TripleBand at hb; omega) (trialPrior f i) w
  change |trialAtRank A B i _ - _| ≤ E * (i.natAbs*q i/P^2)
  unfold trialAtRank LastTools.smean
  rw [← h₁,← h₂]
  simpa only [trialCentral,trialSized,tripleProductWeight,NNReal.coe_zero,one_pow,one_mul,
    mul_one,mul_zero,zero_mul,add_zero,w,Nat.cast_ofNat,E,H,Z,q] using ht

end Window.Pairs
