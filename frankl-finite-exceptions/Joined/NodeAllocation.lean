module

public import Joined.NodeRecipients

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_allocation {N s g : ℕ} (label : Fin s ↪ Fin N)
    (A B : Finset ℕ) (hd : Disjoint A B) (ha : 0 < A.card) (hb : 0 < B.card)
    (hga : 4*(s/A.card+1) ≤ g) (hgb : 4*(s/B.card+1) ≤ g)
    (X : Finset ℕ) (hx : X ⊆ A ∨ X ⊆ B) :
    let Q := nodeRecipients label A B
    4*(Q X).card ≤ X.card*g ∧
    (∀ Y Z, Disjoint Y Z → Y ∪ Z = X → Q X = Q Y ∪ Q Z ∧ Disjoint (Q Y) (Q Z)) ∧
    ∃ C I : Finset ℕ, (C = A ∨ C = B) ∧ X ⊆ C ∧ I.card = X.card ∧
      (Q X).card ≤ X.card*(s/C.card+1) ∧ ∀ m : ℕ, m ≤ s →
        let H := (univ.filter fun j : Fin s => j.val < m).map label
        (H ∩ Q X).card = (receivedSlots 0 m C.card I).card := by
  intro Q
  obtain ⟨C,hc,hs⟩ : ∃ C, (C = A ∨ C = B) ∧ X ⊆ C := by
    exact hx.elim (fun h => ⟨A,Or.inl rfl,h⟩) (fun h => ⟨B,Or.inr rfl,h⟩)
  have hp : 0 < C.card := hc.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  have hg : 4*(s/C.card+1) ≤ g := hc.elim (fun e => e.symm ▸ hga) (fun e => e.symm ▸ hgb)
  obtain ⟨_,_,hu,he⟩ := node_recipients label A B hd ha hb
  obtain ⟨I,hi,hm⟩ := node_slots_card label C X hp hs
  have hq : Q X = nodeSlots label C X := he C hc X hs
  have hfull : (Q X).card ≤ X.card*(s/C.card+1) := by
    have h := (hm s le_rfl).2
    have hf : (univ.filter fun j : Fin s => j.val < s) = univ := filter_true_of_mem fun j _ => j.isLt
    rw [hf,← hq,inter_eq_right.mpr (hu X)] at h
    exact h
  refine ⟨?_,?_,C,I,hc,hs,hi,hfull,?_⟩
  · exact (Nat.mul_le_mul_left 4 hfull).trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hg)
  · rintro Y Z hy rfl
    rw [hq,show Q Y = _ from he C hc Y (subset_union_left.trans hs),
      show Q Z = _ from he C hc Z (subset_union_right.trans hs)]
    exact (node_slots label C hp).2.2 _ _ hy
  · intro m h
    rw [hq]
    exact (hm m h).1

end Window.Pairs
