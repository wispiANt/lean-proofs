module

public import Joined.TrialAggregateDisjoint
public import Joined.TrialAggregatePair

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialSized {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a b k m : ℕ)
    (f g : Finset α → Finset β → ℝ) (W : Finset α → Finset α → Finset β → Finset β → ℝ) :=
  LastTools.smean univ a fun X => LastTools.smean (univ \ X) b fun Y =>
    LastTools.smean univ k fun U => LastTools.smean (univ \ U) m fun V =>
      f X U * g Y V * W X Y U V

theorem trial_split_disjoint {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β) (l h : ℤ)
    (f g : ℤ → Finset α → Finset β → Bool) (X Y : TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (weight : ℝ → ℝ → ℝ)
    (i j : ℤ) (hi : i ∈ Icc l h) (hj : j ∈ Icc l h) (F G : Bool → ℝ) :
    let z := i+j
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    TrialReadFits A B l h s t → TrialReadFits C D l h s t →
    TrialReads A B true l h s t f X → TrialReads C D false l h s t g Y →
    (𝔼 p : TrialOrders α β, 𝔼 o ∈ trialOrdersAt α β s t,
      F (decide (i ≤ X (p*o))) * G (decide (j ≤ Y (p*o))) *
        trialSplitWeight A C B D c d P weight z p o i) =
      trialSized ((A.card : ℤ)+i).toNat ((C.card : ℤ)+j).toNat
        ((B.card : ℤ)-i).toNat ((D.card : ℤ)-j).toNat
        (fun x u => F (f i x u)) (fun y v => G (g j y v)) (trialRankWeight c d P weight z) := by
  intro z s t ha hb hX hY
  obtain ⟨h₁,h₂,hs,h₃,h₄,ht⟩ := ha
  obtain ⟨h₅,h₆,_,h₇,h₈,_⟩ := hb
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  obtain ⟨hA,hC,hAC,_⟩ := trial_front_back α s (A.card+i) (C.card+j)
    (by omega) (by omega) (by omega) (by omega) hs
  obtain ⟨hB,hD,hBD,_⟩ := trial_front_back β t (B.card-i) (D.card-j)
    (by omega) (by omega) (by omega) (by omega) ht
  have h1 : (A.card : ℤ)+i+(C.card+j) ≤ s := by unfold s z; omega
  have h2 : (B.card : ℤ)-i+(D.card-j) ≤ t := by unfold t z; omega
  have he := trial_aggregate_disjoint (trialOrdersAt α β s t)
    (trial_order_preserves s t).1 Prod.fst Prod.snd _ _ _ _ (hAC h1) (hBD h2)
    (fun x u => F (f i x u)) (fun y v => G (g j y v)) (trialRankWeight c d P weight z)
  refine Eq.trans ?_ (he.trans ?_)
  · refine expect_congr rfl fun p _ => expect_congr rfl fun o _ => ?_
    rw [← Bool.eq_iff_iff.mpr (((hX (p*o)).2 i hi).trans decide_eq_true_iff.symm),
        ← Bool.eq_iff_iff.mpr (((hY (p*o)).2 j hj).trans decide_eq_true_iff.symm)]
    unfold trialSplitWeight
    rw [show z-i=j by unfold z;omega]
    rfl
  · unfold trialCentral trialSized
    conv_rhs => rw [← hA,← hB,← hC,← hD]
    simp only [Int.toNat_natCast]

end Window.Pairs
