module

public import Mathlib.Logic.Equiv.Sum
public import Joined.WindowMerge.PoolSampling

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

abbrev MergePositions (K : ℕ) (A B O : Type*) := (Fin K ⊕ A) ⊕ ((Fin K ⊕ B) ⊕ (Fin K ⊕ O))

/-- The AB edge with B as its selected pool uses A as the partner
list and leaves the O positions among the unmarked positions. -/
def mergeBAOrder (K : ℕ) (A B O : Type*) :
    PoolPositions K B (A ⊕ (Fin K ⊕ O)) ≃ MergePositions K A B O :=
  (Equiv.sumCongr (Equiv.refl (Fin K ⊕ B)) (Equiv.sumAssoc (Fin K) A (Fin K ⊕ O)).symm).trans
    ((Equiv.sumAssoc (Fin K ⊕ B) (Fin K ⊕ A) (Fin K ⊕ O)).symm.trans
      ((Equiv.sumCongr (Equiv.sumComm (Fin K ⊕ B) (Fin K ⊕ A)) (Equiv.refl (Fin K ⊕ O))).trans
        (Equiv.sumAssoc (Fin K ⊕ A) (Fin K ⊕ B) (Fin K ⊕ O))))

/-- The BO edge with B as its selected pool uses O as the partner
list and leaves the A positions among the unmarked positions. -/
def mergeBOOrder (K : ℕ) (A B O : Type*) :
    PoolPositions K B (O ⊕ (Fin K ⊕ A)) ≃ MergePositions K A B O :=
  (Equiv.sumCongr (Equiv.refl (Fin K ⊕ B)) (Equiv.sumAssoc (Fin K) O (Fin K ⊕ A)).symm).trans
    ((Equiv.sumAssoc (Fin K ⊕ B) (Fin K ⊕ O) (Fin K ⊕ A)).symm.trans
      (Equiv.sumComm ((Fin K ⊕ B) ⊕ (Fin K ⊕ O)) (Fin K ⊕ A)))

theorem merge_BA_gap {K : ℕ} {A B O α : Type*} (v : α → ℝ)
    (p : MergePositions K A B O ≃ α) (j : Fin K) :
    poolSlot v j.val ((mergeBAOrder K A B O).trans p) =
      v (p (.inr (.inl (.inl j))))-v (p (.inl (.inl j))) := by
  rw [poolSlot,dite_eq_left j.isLt]
  rfl

theorem merge_BO_gap {K : ℕ} {A B O α : Type*} (v : α → ℝ)
    (p : MergePositions K A B O ≃ α) (j : Fin K) :
    poolSlot v j.val ((mergeBOOrder K A B O).trans p) =
      v (p (.inr (.inl (.inl j))))-v (p (.inr (.inr (.inl j)))) := by
  rw [poolSlot,dite_eq_left j.isLt]
  rfl

theorem merge_BA_BO_reference_pool {K : ℕ} {A B O α : Type*} [Fintype B] [DecidableEq α]
    (p : MergePositions K A B O ≃ α) :
    referencePool ((mergeBAOrder K A B O).trans p) =
      referencePool ((mergeBOOrder K A B O).trans p) := rfl

/-- Reindexing all positions preserves the uniform ordering measure,
including when the expected observable also contains the mark law. -/
theorem uniform_reference_reindex {L L' α : Type*} [Fintype L] [Fintype L'] [Fintype α]
    [DecidableEq L] [DecidableEq L'] [DecidableEq α]
    (E : L' ≃ L) (f : (L' ≃ α) → ℝ) :
    (∑ p : L ≃ α, f (E.trans p))/(Fintype.card (L ≃ α):ℝ) =
      (∑ p : L' ≃ α, f p)/(Fintype.card (L' ≃ α):ℝ) := by
  let T : (L ≃ α) ≃ (L' ≃ α) := Equiv.equivCongr E.symm (Equiv.refl α)
  have hT (p : L ≃ α) : T p = E.trans p := by
    ext x
    simp [T,Equiv.equivCongr_apply_apply]
  simp only [← hT,Equiv.sum_comp T,Fintype.card_congr T]

end
end WindowMerge
