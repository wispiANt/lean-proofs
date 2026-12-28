module

public import Joined.Layout.NodeLayoutJoin

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

/-- An initial segment of given size of a finite set of rows. -/
theorem exists_initial_part (B : Finset ℕ) {a : ℕ} (h : a ≤ B.card) :
    ∃ A ⊆ B, A.card = a ∧ ∀ x ∈ A, ∀ y ∈ B \ A, x < y := by
  classical
  induction a with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ a ih =>
    obtain ⟨A,hs,hc,ho⟩ := ih (by omega)
    have hne : (B \ A).Nonempty := by
      rw [← card_pos,card_sdiff_of_subset hs]; omega
    have hm := min'_mem _ hne
    refine ⟨insert ((B \ A).min' hne) A,insert_subset (mem_sdiff.mp hm).1 hs,?_,?_⟩
    · rw [card_insert_of_notMem (mem_sdiff.mp hm).2,hc]
    · intro x hx y hy
      obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
      rw [mem_insert,not_or] at hy₂
      have hy' := mem_sdiff.mpr ⟨hy₁,hy₂.2⟩
      rcases mem_insert.mp hx with rfl|hx
      · exact lt_of_le_of_ne (min'_le _ _ hy') (Ne.symm hy₂.1)
      · exact ho x hx y hy'

theorem node_layout_build {q n g t : ℕ} (h : NodeAssembly q n g t)
    (B : Finset ℕ) (hc : B.card = n) :
    ∃ U V L R, NodeLayout q t (B,g) U V L R ∧ (3 < n → (B,g) ∈ U) ∧
      (∀ j ∈ U, j ≠ (B,g) → 20 ≤ g → 5*j.1.card ≤ 3*n) := by
  induction h generalizing B with
  | pair =>
    refine ⟨∅,{(B,1)},id,id,?_,by omega,by simp⟩
    simpa only [hc] using node_layout_leaf q B (Or.inl hc)
  | triple =>
    refine ⟨∅,{(B,1)},id,id,?_,by omega,by simp⟩
    simpa only [hc] using node_layout_leaf q B (Or.inr hc)
  | @join a b u v g t w _ _ hf ia ib =>
    obtain ⟨A,hs,ha,ho⟩ := exists_initial_part B (show a ≤ B.card by omega)
    let C := B \ A
    have hb : C.card = b := by unfold C;rw [card_sdiff_of_subset hs];omega
    obtain ⟨U,V,l,r,h₁,_⟩ := ia A ha
    obtain ⟨X,Y,d,e,h₂,_⟩ := ib C hb
    have hi : NodeLinks q (B,g) (A,u) (C,v) := by
      refine ⟨disjoint_sdiff_self_right,union_sdiff_of_subset hs,?_⟩
      simpa only [ha,hb] using hf
    obtain ⟨L,R,h⟩ := node_layout_join h₁ h₂ hi ho
    refine ⟨_,_,L,R,h,fun _ => mem_insert_self _ _,?_⟩
    intro j hj hne hg
    obtain ⟨_,_,h₃,h₄⟩ := hf.2.2.2.2.2.2.2.2.2 hg
    rcases mem_union.mp ((mem_insert.mp hj).resolve_left hne) with hx|hx
    · have : j.1.card ≤ A.card := card_le_card (h₁.1 j hx).2
      omega
    · have : j.1.card ≤ C.card := card_le_card (h₂.1 j hx).2
      omega

end Window.Pairs
