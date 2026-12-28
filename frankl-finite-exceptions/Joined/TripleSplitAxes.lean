module

public import Joined.TripleObservedAxis
public import Joined.TripleSizedSwap
public import Joined.TripleSplitDisjoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_split_axes (p₁ p₂ : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) (u₁ v₁ : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (f g : ℤ → Finset α → Finset β → Bool) (X Y : TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (hc : ∑ x : α, c x = 0) (hd : ∑ y : β, d y = 0)
    (L : ℝ) (hL : 0 ≤ L) (hbc : ∀ x, |c x| ≤ L) (hbd : ∀ y, |d y| ≤ L)
    (P η S R : ℝ) (hP : 1 ≤ P) (hη : 0 < η) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hf : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (hg : trialCutoffAverage C D l h g (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (i : ℤ) (hi : i ∈ Icc l h) (n₁ n₂ : ℕ)
    (hlayout : TripleLayout A C B D l h n₁ n₂ η P) :
    let weight := tripleProductWeight p₁ p₂ N u₁ v₁
    let W := fun X Y U V => weight (trialPartScore c d P X U) (trialPartScore c d P Y V)
    let s := (A.card : ℤ)+C.card+i
    let t := (B.card : ℤ)+D.card-i
    let q : ℝ := if i = 0 then 1 else min 1 (R*S^4/(i.natAbs : ℝ)^4)
    let cost (u : ℝ × ℝ) :=
      let Z := 2*(u.1^2*(p₁:ℝ)+u.2^2*(p₂:ℝ))
      let H := N*(1+Z)
      (8*L*H/η + 4*(N*Z)*L^2 + 800*N/η^2 + 10*L*H/η)
    TrialReadFits A B l h s t → TrialReadFits C D l h s t →
    TrialReads A B true l h s t f X → TrialReads C D false l h s t g Y →
    |(𝔼 p : TrialOrders α β, 𝔼 o ∈ trialOrdersAt α β s t,
      cutoffDifference (X (p*o)) i * tripleSplitWeight A C B D c d P weight i p o i) -
      trialCentral A C B D (trialPrior f i) (fun _ _ => 1) W| ≤ cost u₁*(i.natAbs*q/P^2) ∧
    |(𝔼 p : TrialOrders α β, 𝔼 o ∈ trialOrdersAt α β s t,
      tripleSplitWeight A C B D c d P weight i p o 0 * cutoffDifference (Y (p*o)) i) -
      trialCentral A C B D (fun _ _ => 1) (trialPrior g i) W| ≤ cost v₁*(i.natAbs*q/P^2) := by
  intro weight W s t q cost hfit hfit' hX hY
  have hz : 0 ∈ Icc l h := mem_Icc.mpr ⟨hl,hh⟩
  constructor
  · obtain ⟨ha,hb⟩ := hlayout i hi 0 hz
    simp only [add_zero,sub_zero,Int.toNat_natCast] at ha hb
    have e := triple_split_disjoint A C B D l h f g X Y c d P weight i 0 hi hz
      (fun b => (if b then 1 else 0)-baseline i) (fun _ => 1)
    simp only [add_zero,sub_zero,Int.toNat_natCast,decide_eq_true_eq,mul_one] at e
    unfold cutoffDifference
    rw [e hfit hfit' hX hY]
    exact triple_observed_axis p₁ p₂ N hN u₁ v₁ A C B D true l h s t hl hh f X c d hc hd
      L hL hbc hbd P η S R hP hη hS hR hf i hi n₁ n₂ hfit hX ha hb
  · obtain ⟨ha,hb⟩ := hlayout 0 hz i hi
    simp only [add_zero,sub_zero,Int.toNat_natCast] at ha hb
    have swap (n m a b x y : ℕ) (h : TripleBand n m a b x y η P) : TripleBand n m b a y x η P := by
      unfold TripleBand at *
      tauto
    have e := triple_split_disjoint A C B D l h f g X Y c d P weight 0 i hz hi
      (fun _ => 1) (fun b => (if b then 1 else 0)-baseline i)
    simp only [zero_add,add_zero,sub_zero,Int.toNat_natCast,decide_eq_true_eq,one_mul] at e
    have e' := e hfit hfit' hX hY
    simp only [mul_comm] at e' ⊢
    unfold cutoffDifference
    rw [e']
    change |trialSized A.card _ B.card _ _ (trialSigned g i) W -
      trialSized A.card C.card B.card D.card _ (trialPrior g i) W| ≤ _
    unfold W weight
    rw [triple_sized_swap p₁ p₂ N u₁ v₁,triple_sized_swap p₁ p₂ N u₁ v₁]
    simpa only [cost,q,mul_comm] using! triple_observed_axis p₁ p₂ N hN v₁ u₁ C A D B false l h s t hl hh g Y c d hc hd
      L hL hbc hbd P η S R hP hη hS hR hg i hi n₁ n₂ hfit' hY (swap _ _ _ _ _ _ ha) (swap _ _ _ _ _ _ hb)

end Window.Pairs
