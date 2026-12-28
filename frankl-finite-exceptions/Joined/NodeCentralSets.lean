module

public import Joined.NodeTrialSingle

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_central_sets (n x y z : ℕ) (h : x+y+z ≤ n) :
    ∃ A B C : Row n, A.card = x ∧ B.card = y ∧ C.card = z ∧
      Disjoint A B ∧ Disjoint (A ∪ B) C := by
  have hu : (univ : Row n).card = n := by simp
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (show x ≤ (univ : Row n).card by omega)
  obtain ⟨B,hb,hb'⟩ := exists_subset_card_eq (show y ≤ Aᶜ.card by rw [card_compl,Fintype.card_fin];omega)
  have hd : Disjoint A B := disjoint_compl_right.mono_right hb
  obtain ⟨C,hc,hc'⟩ := exists_subset_card_eq (show z ≤ (A ∪ B)ᶜ.card by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd];omega)
  exact ⟨A,B,C,ha,hb',hc',hd,disjoint_compl_right.mono_right hc⟩

end Window.Pairs
