module

public import Joined.Layout.NodeLayoutLeaf

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_layout_regions {q t w : ℕ} {i a b : RowVertex} {U V X Y : Finset RowVertex}
    {l r d e : RowVertex → RowVertex} (ha : NodeLayout q t a U V l r)
    (hb : NodeLayout q w b X Y d e) (hi : NodeLinks q i a b) :
    Disjoint U X ∧ Disjoint V Y ∧ i ∉ U ∪ X ∧
    (∀ j ∈ U ∪ X, 0 < j.1.card ∧ j.1 ⊆ i.1 ∧ 5*j.1.card ≤ 4*i.1.card) ∧
    (∀ j ∈ V ∪ Y, (j.1.card = 2 ∨ j.1.card = 3) ∧ j.1 ⊆ i.1) ∧
    NodeNested (insert i (U ∪ X)) := by
  obtain ⟨hd,he,h₁,h₂,h₃,h₄,_⟩ := hi
  have hc : i.1.card = a.1.card+b.1.card := by rw [← he,card_union_of_disjoint hd]
  have ia : a.1 ⊆ i.1 := by rw [← he];exact subset_union_left
  have ib : b.1 ⊆ i.1 := by rw [← he];exact subset_union_right
  have bound (j) (hj : j ∈ U ∪ X) : 0 < j.1.card ∧ j.1 ⊆ i.1 ∧ 5*j.1.card ≤ 4*i.1.card := by
    rcases mem_union.mp hj with h|h
    · obtain ⟨hp,hs⟩ := ha.1 j h
      exact ⟨hp,hs.trans ia,by have := card_le_card hs;omega⟩
    · obtain ⟨hp,hs⟩ := hb.1 j h
      exact ⟨hp,hs.trans ib,by have := card_le_card hs;omega⟩
  have cross (j) (hj : j ∈ U) (k) (hk : k ∈ X) := hd.mono (ha.1 j hj).2 (hb.1 k hk).2
  refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_,fun h => ?_,bound,?_,?_⟩
  · intro j hj hk
    exact (card_pos.mp (ha.1 j hj).1).ne_empty (disjoint_self.mp (cross j hj j hk))
  · intro j hj hk
    obtain ⟨hp,hs⟩ := ha.2.1 j hj
    have hz := disjoint_self.mp (hd.mono hs (hb.2.1 j hk).2)
    change j.1 = ∅ at hz
    rw [hz,card_empty] at hp
    omega
  · have := (bound i h).2.2
    omega
  · intro j hj
    rcases mem_union.mp hj with h|h
    · exact ⟨(ha.2.1 j h).1,(ha.2.1 j h).2.trans ia⟩
    · exact ⟨(hb.2.1 j h).1,(hb.2.1 j h).2.trans ib⟩
  · intro j hj k hk hne hnd hle
    rcases mem_insert.mp hk with rfl|hk'
    · exact (bound _ ((mem_insert.mp hj).resolve_left hne)).2.2
    rcases mem_insert.mp hj with rfl|hj'
    · have := (bound k hk').2.2
      omega
    rcases mem_union.mp hj' with hj'|hj' <;> rcases mem_union.mp hk' with hk'|hk'
    · exact ha.2.2.2.2.1 j hj' k hk' hne hnd hle
    · exact (hnd (cross _ hj' _ hk')).elim
    · exact (hnd (cross _ hk' _ hj').symm).elim
    · exact hb.2.2.2.2.1 j hj' k hk' hne hnd hle

end Window.Pairs
