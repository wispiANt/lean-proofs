module

public import Joined.Layout.NodeLayoutIdentities

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_layout_side {q t : ℕ} {root : RowVertex} {U V : Finset RowVertex}
    {l r : RowVertex → RowVertex} (ha : NodeLayout q t root U V l r) (hi : root ∈ U)
    (i : RowVertex) (hi' : i ∈ U ∪ V) (hne : i ≠ root) :
    i.1 ⊆ (l root).1 ∨ i.1 ⊆ (r root).1 := by
  have hc := (node_layout_identities ha hi).2.1
  have hs (j) (hj : j ∈ U ∪ V) : j.1 ⊆ root.1 := by
    rcases mem_union.mp hj with h|h
    · exact (ha.1 j h).2
    · exact (ha.2.1 j h).2
  induction i using (measure (fun i : RowVertex => root.1.card - i.1.card)).wf.induction with
  | h i ih =>
    have he : ∃ j ∈ U, i = l j ∨ i = r j := by
      by_contra! hn
      have he := hc (fun j => if i = j then 1 else 0)
      have hz : (∑ j ∈ U, ((if i = l j then (1:ℝ) else 0) + if i = r j then 1 else 0)) = 0 :=
        sum_eq_zero fun j hj => by simp [(hn j hj).1,(hn j hj).2]
      rw [hz] at he
      simp [hne,hi'] at he
    obtain ⟨j,hj,h⟩ := he
    by_cases hroot : j = root
    · subst j;rcases h with rfl|rfl
      · exact Or.inl Subset.rfl
      · exact Or.inr Subset.rfl
    obtain ⟨hd,hu,h₁,h₂,_⟩ := ha.2.2.2.2.2.1 j hj
    have hj' := mem_union_left V hj
    have hjc := card_le_card (hs _ hj')
    have hcard : j.1.card = (l j).1.card + (r j).1.card := by rw [← hu,card_union_of_disjoint hd]
    have hsub : i.1 ⊆ j.1 := by
      rw [← hu]
      rcases h with rfl|rfl
      · exact subset_union_left
      · exact subset_union_right
    have hlt : root.1.card - j.1.card < root.1.card - i.1.card := by
      rcases h with rfl|rfl <;> omega
    exact (ih j hlt hj' hroot).imp (Subset.trans hsub) (Subset.trans hsub)

end Window.Pairs
