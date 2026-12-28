module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Window.Pairs
noncomputable section

private theorem mem_swap_map {α : Type*} [DecidableEq α] (a b x : α) (S : Finset α) :
    x ∈ S.map (Equiv.swap a b).toEmbedding ↔ Equiv.swap a b x ∈ S := by
  rw [mem_map_equiv]
  rfl

private theorem swap_map_of_move {α : Type*} [DecidableEq α] (a b : α) {S : Finset α}
    (ha : a ∈ S) (hb : b ∉ S) :
    S.map (Equiv.swap a b).toEmbedding = insert b (S.erase a) := by
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  ext x
  rw [mem_swap_map]
  by_cases hxa : x = a
  · subst x
    simp [hab,hb]
  by_cases hxb : x = b
  · subst x
    simp [ha]
  simp [hxa,hxb,Equiv.swap_apply_of_ne_of_ne hxa hxb]

private theorem swap_map_eq_of_mem_iff {α : Type*} [DecidableEq α] (a b : α)
    (S : Finset α) (h : a ∈ S ↔ b ∈ S) : S.map (Equiv.swap a b).toEmbedding = S := by
  ext x
  rw [mem_swap_map]
  by_cases hxa : x = a
  · subst x
    simpa only [Equiv.swap_apply_left] using h.symm
  by_cases hxb : x = b
  · subst x
    simpa only [Equiv.swap_apply_right] using h
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- The partition certificate of §31.1 survives a right shift of its
aggregate. The shifted row retains the residual condition, its target
row can be shifted if needed, and the total number of exchanges does
not increase. -/
theorem artificial_partition_shift {α : Type*} [DecidableEq α]
    (r : ℕ) (A : Finset α) (rows targets : Fin r → Finset α)
    (rowOK accepted : Finset α → Prop) (a b : α) (ha : a ∈ A) (hb : b ∉ A)
    (hpartition : ∀ x, x ∈ A ↔ ∃ i, x ∈ rows i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (rows i) (rows j))
    (hrows : ∀ i, rowOK (rows i))
    (htargets : ∀ i, accepted (targets i))
    (hsize : ∀ i, (rows i).card = (targets i).card)
    (hrowShift : ∀ X, rowOK X → a ∈ X → b ∉ X → rowOK (insert b (X.erase a)))
    (htargetShift : ∀ X, accepted X → a ∈ X → b ∉ X → accepted (insert b (X.erase a))) :
    ∃ (R T : Fin r → Finset α),
      (∀ x, x ∈ insert b (A.erase a) ↔ ∃ i, x ∈ R i) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      (∀ i, rowOK (R i) ∧ accepted (T i) ∧ (R i).card = (T i).card) ∧
      (∑ i, (R i \ T i).card) ≤ ∑ i, (rows i \ targets i).card := by
  let e := (Equiv.swap a b).toEmbedding
  let R (i : Fin r) := (rows i).map e
  let T (i : Fin r) :=
    if a ∈ rows i ∧ a ∈ targets i ∧ b ∉ targets i then insert b ((targets i).erase a)
    else targets i
  have hbrow (i : Fin r) : b ∉ rows i := fun h => hb ((hpartition b).mpr ⟨i,h⟩)
  have hswapA : A.map e = insert b (A.erase a) := swap_map_of_move a b ha hb
  refine ⟨R,T,?_,?_,?_,?_⟩
  · intro x
    rw [← hswapA]
    simpa only [R,e,mem_swap_map] using hpartition (Equiv.swap a b x)
  · intro i j hij
    rw [disjoint_left]
    intro x hx hy
    exact disjoint_left.mp (hdisj i j hij) ((mem_swap_map a b x _).mp hx) ((mem_swap_map a b x _).mp hy)
  · intro i
    have hRc : (R i).card = (rows i).card := card_map e
    have hTc : (T i).card = (targets i).card := by
      unfold T
      split
      · rename_i h
        rw [← swap_map_of_move a b h.2.1 h.2.2,card_map]
      · rfl
    refine ⟨?_,?_,hRc.trans ((hsize i).trans hTc.symm)⟩
    · by_cases hi : a ∈ rows i
      · rw [show R i = insert b ((rows i).erase a) from swap_map_of_move a b hi (hbrow i)]
        exact hrowShift _ (hrows i) hi (hbrow i)
      · rw [show R i = rows i from swap_map_eq_of_mem_iff a b _ (iff_of_false hi (hbrow i))]
        exact hrows i
    · unfold T
      split
      · rename_i h
        exact htargetShift _ (htargets i) h.2.1 h.2.2
      · exact htargets i
  · apply sum_le_sum
    intro i _
    by_cases hi : a ∈ rows i
    · by_cases hopp : a ∉ targets i ∧ b ∈ targets i
      · have hT : T i = targets i := by simp [T,hopp.1]
        rw [show R i = insert b ((rows i).erase a) from swap_map_of_move a b hi (hbrow i),hT]
        apply card_le_card
        intro x hx
        obtain ⟨hx,hxt⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨(mem_insert.mp hx).elim
          (fun h => False.elim (hxt (h ▸ hopp.2))) mem_of_mem_erase,hxt⟩
      · have hm : T i = (targets i).map e := by
          by_cases hat : a ∈ targets i <;> by_cases hbt : b ∈ targets i
          · simpa [T,hi,hat,hbt] using (swap_map_eq_of_mem_iff a b (targets i) (iff_of_true hat hbt)).symm
          · simpa [T,hi,hat,hbt] using (swap_map_of_move a b hat hbt).symm
          · exact False.elim (hopp ⟨hat,hbt⟩)
          · simpa [T,hi,hat,hbt] using (swap_map_eq_of_mem_iff a b (targets i) (iff_of_false hat hbt)).symm
        rw [show R i = (rows i).map e from rfl,hm,← Finset.map_sdiff,card_map]
    · rw [show R i = rows i from swap_map_eq_of_mem_iff a b _ (iff_of_false hi (hbrow i)),
        show T i = targets i by simp [T,hi]]

end
end Window.Pairs
