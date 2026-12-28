module

public import Joined.NodeDesignRanks

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def nodeSlots {N s : ℕ} (label : Fin s ↪ Fin N) (B A : Finset ℕ) : Row N :=
  (univ.filter fun j : Fin s => ∃ h : 0 < B.card,
    B.orderEmbOfFin rfl ⟨j.val % B.card,Nat.mod_lt _ h⟩ ∈ A).map label

theorem node_slots {N s : ℕ} (label : Fin s ↪ Fin N) (B : Finset ℕ) (hb : 0 < B.card) :
    nodeSlots label B B = univ.map label ∧
    (∀ A, nodeSlots label B A ⊆ univ.map label) ∧
    ∀ A C, Disjoint A C →
      nodeSlots label B (A∪C) = nodeSlots label B A ∪ nodeSlots label B C ∧
      Disjoint (nodeSlots label B A) (nodeSlots label B C) := by
  classical
  have h (A) (x) : x ∈ nodeSlots label B A ↔
      ∃ j : Fin s, B.orderEmbOfFin rfl ⟨j.val % B.card,Nat.mod_lt _ hb⟩ ∈ A ∧ label j = x := by
    simp only [nodeSlots,mem_map,mem_filter,mem_univ,true_and]
    exact exists_congr fun j => and_congr_left' ⟨fun ⟨_,h⟩ => h,fun h => ⟨hb,h⟩⟩
  refine ⟨?_,fun _ => map_subset_map.mpr (filter_subset _ _),?_⟩
  · ext x
    simp only [h,mem_map,mem_univ,true_and,orderEmbOfFin_mem]
  intro A C hd
  constructor
  · ext x
    simp only [h,mem_union]
    grind
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := (h _ _).mp hx
    obtain ⟨j,hj,he⟩ := (h _ _).mp hy
    obtain rfl := label.injective he
    exact disjoint_left.mp hd hi hj

end Window.Pairs
