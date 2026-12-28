module

public import Joined.WindowHomogeneous.FixedSpace
public import Joined.WindowHomogeneous.SplitPass

@[expose] public section

/-! The scores of the two pools as slot scores. -/

open MeasureTheory WindowMerge Finset
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {N d a b n : ℕ}

theorem slot_scores (slot : Fin n × Fin 3 ↪ MergePos N d a b)
    (hs : ∀ i j, ((∃ x, slot (i,j) = .inl x) ↔ j = 0) ∧
      ((∃ x, slot (i,j) = .inr (.inl x)) ↔ j = 1))
    (p : MergePos N d a b ≃ Fin N) (v : Fin N → ℝ) (x : Fin (n+1) → StartOneTriple) (s t : ℝ) :
    (∑ i ∈ splitA slot p Sum.inl x s, v i = slotScore (paddedScores slot p v)
        (baseLeft slot p v) (fun i => startOneTripleAStrict (x i) s)) ∧
      (∑ i ∈ splitB slot p (Sum.inr ∘ Sum.inl) x s t, v i = slotScore (paddedScores slot p v)
        (baseRight slot p v) (fun i => startOneTripleBStrict s (x i) t)) := by
  constructor
  · unfold splitA baseLeft
    exact padded_row_score slot p Sum.inl 0 Sum.inl_injective
      (fun j i u hj => (hs i u).1.mp ⟨j,hj.symm⟩)
      (fun i => by obtain ⟨j,hj⟩ := (hs i 0).1.mpr rfl; exact ⟨j,hj.symm⟩) v _
  · unfold splitB baseRight
    exact padded_row_score slot p (Sum.inr ∘ Sum.inl) 1
      (Sum.inr_injective.comp Sum.inl_injective)
      (fun j i u hj => (hs i u).2.mp ⟨j,hj.symm⟩)
      (fun i => by obtain ⟨j,hj⟩ := (hs i 1).2.mpr rfl; exact ⟨j,hj.symm⟩) v _

theorem pool_scores (g : Geo N d a b) (v : Fin N → ℝ) {C : Type} (x : mSpace N d a b C)
    (s t : ℝ) : (∑ i ∈ poolA g x s, v i = slotScore (mV g v x.1.1)
        (baseLeft (mSlot g x.1.1.1) x.1.1.2 v) (fun i => startOneTripleAStrict (x.2 i) s)) ∧
      (∑ i ∈ poolB g x s t, v i = slotScore (mV g v x.1.1)
        (baseRight (mSlot g x.1.1.1) x.1.1.2 v) (fun i => startOneTripleBStrict s (x.2 i) t)) :=
  slot_scores (mSlot g x.1.1.1) (mSlot_kind g _) x.1.1.2 v x.2 s t

end
end WindowHomogeneous
