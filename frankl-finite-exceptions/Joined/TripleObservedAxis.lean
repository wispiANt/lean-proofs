module

public import Joined.TrialCommonProfile
public import Joined.TrialObservedSupport
public import Joined.TrialRankSupport
public import Joined.TrialSignedEndpoint
public import Joined.TripleAxisPath

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_observed_axis (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u v : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (front : Bool) (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f : ℤ → Finset α → Finset β → Bool) (X : TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P η S R : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hf : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (i : ℤ) (hi : i ∈ Icc l h) (n₁ n₂ : ℕ) :
    let q : ℝ := if i = 0 then 1 else min 1 (R*S^4/(i.natAbs : ℝ)^4)
    let a := ((A.card : ℤ)+i).toNat
    let k := ((B.card : ℤ)-i).toNat
    let Z := 2*(u.1^2*(p₁:ℝ)+u.2^2*(p₂:ℝ))
    let H := N*(1+Z)
    let W := fun X Y U V => tripleProductWeight p₁ p₂ N u v (trialPartScore c d P X U) (trialPartScore c d P Y V)
    TrialReadFits A B l h s t → TrialReads A B front l h s t f X →
    TripleBand (Fintype.card α) n₁ A.card C.card a C.card η P →
    TripleBand (Fintype.card β) n₂ B.card D.card k D.card η P →
    |trialSized a C.card k D.card (trialSigned f i) (fun _ _ => 1) W -
      trialCentral A C B D (trialPrior f i) (fun _ _ => 1) W| ≤
      (8*L*H/η + 4*(N*Z)*L^2 + 800*N/η^2 + 10*L*H/η) * (i.natAbs*q/P^2) := by
  intro q a k Z H W hfit hX h₁ h₂
  obtain ⟨he,hm⟩ := trial_observed_support A B front l h s t hl hh hfit f X hX S R hS hR hf i hi true (by simp)
  have hq : 0 ≤ q ∧ q ≤ 1 := (trial_common_profile S R hS hR i).1
  obtain ⟨ha,_,_,hb,_,_⟩ := hfit
  rw [mem_Icc] at hi
  rw [abs_sub_comm]
  refine le_trans (triple_axis_path p₁ p₂ N hN u v A.card C.card B.card D.card a k n₁ n₂ i
    (by unfold a; omega) (by unfold k; omega) P η hP hη h₁ h₂ (trialSigned f i)
    (fun x y => trialMarked true i (f i x y)) c hc d hd L q hL hq.1 hbc hbd
    (fun x y => (he x y).le) hm) ?_
  have hp : 0 < P := by linarith
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hq' : q^2 ≤ q := by nlinarith [hq.1,hq.2]
  calc
    _ ≤ (i.natAbs : ℝ) * (((8*L*H/η+4*(N*Z)*L^2+800*N/η^2)/P^2*q+
        (10*L*H/η)/P^2*q)) := by gcongr
    _ = _ := by ring

end Window.Pairs
