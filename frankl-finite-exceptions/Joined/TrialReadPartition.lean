module

public import Joined.TrialOrderPreserves
public import Joined.TrialReadCutoff

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TrialPartition {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) (l h z : ℤ)
    (f g : ℤ → Finset α → Finset β → Bool) (R : Finset α) (S : Finset β) : Prop :=
  ∃ i ∈ Icc l h, ∃ j ∈ Icc l h, i+j=z ∧
    ∃ (X Y : Finset α) (U V : Finset β), Disjoint X Y ∧ Disjoint U V ∧
      X ∪ Y = R ∧ U ∪ V = S ∧ (X.card : ℤ) = A.card+i ∧ (Y.card : ℤ) = C.card+j ∧
      (U.card : ℤ) = B.card-i ∧ (V.card : ℤ) = D.card-j ∧
      f i X U = true ∧ g j Y V = true

theorem trial_read_partition {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β) (l h z : ℤ)
    (f g : ℤ → Finset α → Finset β → Bool) (p o : TrialOrders α β)
    (i j : ℤ) (hi : i ∈ Icc l h) (hj : j ∈ Icc l h) (hz : i+j=z) :
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let X := trialRead A B true s t (p*o) i
    let Y := trialRead C D false s t (p*o) j
    TrialReadFits A B l h s t → TrialReadFits C D l h s t →
    o ∈ trialOrdersAt α β s t → f i X.1 X.2 = true → g j Y.1 Y.2 = true →
    TrialPartition A C B D l h z f g ((trialFront α s).map p.1.toEmbedding)
      ((trialFront β t).map p.2.toEmbedding) := by
  intro s t X Y h₁ h₂ ho hf hg
  obtain ⟨hA,hB,hs,hC,hD,ht⟩ := h₁
  obtain ⟨ha,hb,_,hc,hd,_⟩ := h₂
  simp only [mem_Icc] at hi hj
  have hinside : (A.card : ℤ)+i+(C.card+j) = s := by unfold s; omega
  have houtside : (B.card : ℤ)-i+(D.card-j) = t := by unfold t; omega
  obtain ⟨hx,hy,hxy,hu⟩ := trial_front_back α s (A.card+i) (C.card+j)
    (by omega) (by omega) (by omega) (by omega) hs
  obtain ⟨hv,hw,hvw,hu'⟩ := trial_front_back β t (B.card-i) (D.card-j)
    (by omega) (by omega) (by omega) (by omega) ht
  obtain ⟨he,he'⟩ := (trial_order_preserves s t).2 p o ho
  refine ⟨i,mem_Icc.mpr hi,j,mem_Icc.mpr hj,hz,X.1,Y.1,X.2,Y.2,
    (disjoint_map _).mpr (hxy hinside.le),(disjoint_map _).mpr (hvw houtside.le),
    ?_,?_,?_,?_,?_,?_,hf,hg⟩
  all_goals simp only [X,Y,trialRead,trialSegment,↓reduceIte,Bool.false_eq_true,card_map]
  · rw [← map_union,hu hinside]
    exact he
  · rw [← map_union,hu' houtside]
    exact he'
  · exact hx
  · exact hy
  · exact hv
  · exact hw

end Window.Pairs
