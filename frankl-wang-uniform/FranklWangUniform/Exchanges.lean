module

public import FranklWangUniform.Endpoint

@[expose] public section

namespace FranklWangUniform
open Finset
variable {n a : ℕ} {A B U : Finset (Fin n)}

/-- Transport along exchanges, always replacing a point outside the destination. -/
theorem exchange_induction (P : Finset (Fin n) → Prop) {B : Finset (Fin n)}
    {A : Finset (Fin n)} (hc : A.card = B.card) (h : P A)
    (step : ∀ C, C.card = B.card → P C → ∀ i ∈ C \ B, ∀ j ∈ B \ C,
      P (insert j (C.erase i))) : P B := by
  by_cases he : A = B
  · exact he ▸ h
  have hn : ¬ A ⊆ B := fun e => he (eq_of_subset_of_card_le e hc.ge)
  have hn' : ¬ B ⊆ A := fun e => he (eq_of_subset_of_card_le e hc.le).symm
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hn'
  have c : (insert j (A.erase i)).card = B.card := by
    rw [card_insert_of_notMem (fun h => hj' (mem_of_mem_erase h)),card_erase_add_one hi,hc]
  exact exchange_induction P c (step A hc h i (mem_sdiff.mpr ⟨hi,hi'⟩)
    j (mem_sdiff.mpr ⟨hj,hj'⟩)) step
termination_by (A \ B).card
decreasing_by
  apply card_lt_card
  refine ⟨?_,fun e => ?_⟩
  · intro x hx
    simp only [mem_sdiff,mem_insert,mem_erase] at hx ⊢
    grind
  have e' := e (show i ∈ A \ B from mem_sdiff.mpr ⟨hi,hi'⟩)
  simp at e'
  exact hi' (e'.1.symm ▸ hj)

theorem connected_layer (P : Finset (Fin n) → Prop) (ha : A ∈ U.powersetCard a)
    (hb : B ∈ U.powersetCard a) (h : P A)
    (step : ∀ C ∈ U.powersetCard a, ∀ D ∈ U.powersetCard a,
      (C ∪ D).card ≤ a+1 → P C → P D) : P B := by
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
  suffices B ∈ U.powersetCard a ∧ P B from this.2
  refine exchange_induction (fun C => C ∈ U.powersetCard a ∧ P C)
    ((mem_powersetCard.mp ha).2.trans cb.symm) ⟨ha,h⟩ ?_
  intro C hc hC i hi j hj
  obtain ⟨hi,_⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  have hd : insert j (C.erase i) ∈ U.powersetCard a := mem_powersetCard.mpr
    ⟨insert_subset (sb hj) ((erase_subset _ _).trans (mem_powersetCard.mp hC.1).1),by
      rw [card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),card_erase_add_one hi,hc,cb]⟩
  exact ⟨hd,step _ hC.1 _ hd ((card_le_card (union_subset (subset_insert j C)
    (insert_subset_insert j (erase_subset i C)))).trans (by rw [card_insert_of_notMem hn,hc,cb])) hC.2⟩

theorem bridge_tail (hu : U.card ≤ 3*a) (ha : A ∈ U.powersetCard a)
    (hb : B ∈ U.powersetCard a) (hne : (A ∪ B).card ≤ a+1) :
    ∃ C ∈ U.powersetCard a, (U \ (A ∪ C)).card ≤ a+1 ∧ (U \ (B ∪ C)).card ≤ a+1 := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
  by_cases h : U.card ≤ 2*a+1
  · refine ⟨A,ha,?_,?_⟩
    · rw [union_idempotent,card_sdiff_of_subset sa]; omega
    rw [card_sdiff_of_subset (union_subset sb sa)]
    have := card_le_card (subset_union_left (s₁ := B) (s₂ := A))
    omega
  obtain ⟨C,sc,cc⟩ := exists_subset_card_eq (show a ≤ (U \ (A ∪ B)).card by
    rw [card_sdiff_of_subset (union_subset sa sb)]; omega)
  have s := sc.trans sdiff_subset
  have da : Disjoint A C := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (sc hy)).2 (mem_union_left _ hx)
  have db : Disjoint B C := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (sc hy)).2 (mem_union_right _ hx)
  refine ⟨C,mem_powersetCard.mpr ⟨s,cc⟩,?_,?_⟩
  · rw [card_sdiff_of_subset (union_subset sa s),card_union_of_disjoint da]; omega
  rw [card_sdiff_of_subset (union_subset sb s),card_union_of_disjoint db]; omega

end FranklWangUniform
