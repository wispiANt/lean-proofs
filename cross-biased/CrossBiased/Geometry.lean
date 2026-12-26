module

public import CrossBiased.Statements

@[expose] public section

open Finset
namespace CrossBiased
variable {n d : ℕ}

theorem block_cross {t : ℕ} {R : Rows n} (h : Block t R) : Cross t R := by
  obtain ⟨S,i,j,hs,rfl⟩ := h
  intro x hx y hy
  simp only [row, mem_filter, mem_univ, true_and] at hx hy
  have h₁ : S ⊆ (x ∩ y) ∪ ((S \ x) ∪ (S \ y)) := by
    intro a ha
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have h₂ := (card_le_card h₁).trans (card_union_le _ _)
  have h₃ := card_union_le (S \ x) (S \ y)
  omega

theorem edge_bound {f : Heights d} (hf : Edges f) (X Y : Point d) :
    f X ≤ f Y + ((X \ Y).card : ℤ) := by
  have grow (U V : Point d) : f V ≤ f (U ∪ V) ∧
      f (U ∪ V) ≤ f V + (U.card : ℤ) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a U ha ih =>
      rw [insert_union, card_insert_of_notMem ha]
      by_cases h : a ∈ U ∪ V
      · rw [insert_eq_of_mem h]
        omega
      · have := hf _ _ h
        omega
  have h := (grow Y X).1
  rw [union_comm] at h
  have k := (grow (X \ Y) Y).2
  rw [sdiff_union_self_eq_union] at k
  exact h.trans k

theorem layout_cross (t : ℕ) (S : Point n) (e : Fin d ↪ Fin n)
    (he : ∀ i, e i ∉ S) (f : Heights d) (hf : Edges f) :
    Cross t (layout t S e f) := by
  intro x hx y hy
  simp only [layout, mem_filter, mem_univ, true_and] at hx hy
  let T := traceOn e x \ (traceOn e y)ᶜ
  have hT (a : Fin d) : a ∈ T ↔ e a ∈ x ∧ e a ∈ y := by
    simp [T, traceOn]
  have hs : ((x ∩ S) ∪ (y ∩ S)) ⊆ S := union_subset inter_subset_right inter_subset_right
  have hsub : ((x ∩ S) ∩ (y ∩ S)) ∪ T.map e ⊆ x ∩ y := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,
        (mem_inter.mp (mem_inter.mp h).2).1⟩
    · obtain ⟨b,hb,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ((hT b).mp hb)
  have hd : Disjoint ((x ∩ S) ∩ (y ∩ S)) (T.map e) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,_,rfl⟩ := mem_map.mp hb
    exact he b (mem_inter.mp (mem_inter.mp ha).1).2
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd, card_map] at h
  have h₁ := card_le_card hs
  have h₂ := card_union_add_card_inter (x ∩ S) (y ∩ S)
  have h₃ := edge_bound hf (traceOn e x) (traceOn e y)ᶜ
  change _ ≤ _ + (T.card : ℤ) at h₃
  omega

end CrossBiased
