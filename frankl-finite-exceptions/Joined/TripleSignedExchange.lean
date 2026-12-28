module

public import Joined.TrialSignedExchange

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def tripleSplitWeight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (weight : ℝ → ℝ → ℝ)
    (z : ℤ) (p o : TrialOrders α β) (i : ℤ) :=
  let s := (A.card : ℤ)+C.card+z
  let t := (B.card : ℤ)+D.card-z
  let X := trialRead A B true s t (p*o) i
  let Y := trialRead C D false s t (p*o) (z-i)
  weight (trialPartScore c d P X.1 X.2) (trialPartScore c d P Y.1 Y.2)

noncomputable def tripleSignedDrift {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (weight : ℝ → ℝ → ℝ)
    (z i : ℤ) (p o : TrialOrders α β) : ℝ :=
  let s := (A.card : ℤ)+C.card+z
  let t := (B.card : ℤ)+D.card-z
  let X := trialRead A B true s t (p*o) i
  let Y := trialRead C D false s t (p*o) (z-i)
  (if i ≤ 0 then -1 else 1) *
    trialLocalDrift (fun X Y U V => weight (trialPartScore c d P X U) (trialPartScore c d P Y V)) X.1 Y.1 X.2 Y.2

theorem triple_signed_exchange {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool) (X : TrialOrders α β → ℤ)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (weight : ℝ → ℝ → ℝ)
    (z i : ℤ) (hi : i ∈ Ioc l h) (p : TrialOrders α β) :
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let W := tripleSplitWeight A C B D c d P weight z p
    TrialReadFits A B l h s t → TrialReads A B true l h s t f X →
    (𝔼 o ∈ trialOrdersAt α β s t, cutoffDifference (X (p*o)) i * (W o i - W o (i-1))) =
    (𝔼 o ∈ trialOrdersAt α β s t, if decide (i ≤ X (p*o)) != decide (i ≤ 0) then
      tripleSignedDrift A C B D c d P weight z i p o else 0) := by
  intro s t W hfit hX
  let k := (A.card : ℤ)+i
  let m := (B.card : ℤ)-i
  obtain ⟨ha,hb,hc,hd,he,hg⟩ := hfit
  obtain ⟨hil,hih⟩ := mem_Ioc.mp hi
  let r (o : TrialOrders α β) := trialRead A B true s t (p*o) i
  have heq (o : TrialOrders α β) : trialSigned f i (r o).1 (r o).2 =
      cutoffDifference (X (p*o)) i := by
    unfold trialSigned cutoffDifference
    simp only [show f i (r o).1 (r o).2 = true ↔ i ≤ X (p*o) from
      (hX _).2 i (mem_Icc.mpr ⟨hil.le,hih⟩)]
  have hx := trial_split_exchange s t k m (by unfold k; omega) (by unfold k; omega) hc
    (by unfold m; omega) (by unfold m; omega) hg p (trialSigned f i) (fun X Y U V => weight (trialPartScore c d P X U) (trialPartScore c d P Y V))
  refine Eq.trans ?_ (hx.trans ?_)
  · refine expect_congr rfl fun o _ => ?_
    rw [← heq]
    simp only [W,tripleSplitWeight,trialRead,trialSegment,↓reduceIte,Bool.false_eq_true,k,m,s,t,r,
      show (A.card : ℤ)+(i-1)=A.card+i-1 by omega,
      show (B.card : ℤ)-(i-1)=B.card-i+1 by omega,
      show (C.card : ℤ)+(z-i)=(A.card : ℤ)+C.card+z-(A.card+i : ℤ) by omega,
      show (D.card : ℤ)-(z-i)=(B.card : ℤ)+D.card-z-(B.card-i : ℤ) by omega,
      show (C.card : ℤ)+(z-(i-1))=(A.card : ℤ)+C.card+z-(A.card+i-1 : ℤ) by omega,
      show (D.card : ℤ)-(z-(i-1))=(B.card : ℤ)+D.card-z-(B.card-i+1 : ℤ) by omega]
  · refine expect_congr rfl fun o _ => ?_
    have hmask (u : ℝ) : trialSigned f i (r o).1 (r o).2 * u =
        (if decide (i ≤ X (p*o)) != decide (i ≤ 0) then
          (if i ≤ 0 then -1 else 1) * u else 0) := by
      rw [heq]
      by_cases hj : i ≤ X (p*o) <;> by_cases h0 : i ≤ 0 <;>
        simp [cutoffDifference,baseline,hj,h0]
    unfold tripleSignedDrift
    rw [← hmask]
    simp only [trialRead,trialSegment,↓reduceIte,Bool.false_eq_true,k,m,s,t,r,
      trialLocalDrift,expect_eq_sum_div_card,
      show (C.card : ℤ)+(z-i)=(A.card : ℤ)+C.card+z-(A.card+i : ℤ) by omega,
      show (D.card : ℤ)-(z-i)=(B.card : ℤ)+D.card-z-(B.card-i : ℤ) by omega]

end Window.Pairs
