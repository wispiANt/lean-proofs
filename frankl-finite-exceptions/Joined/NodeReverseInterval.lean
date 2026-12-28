module

public import Mathlib.Data.Fin.Rev
public import Joined.NodeCappedPassing

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_reverse_interval {m n k l : ℕ} (σ : Fin m ↪ Fin n) (π : Equiv.Perm (Fin m))
    (h : k+l = m) :
    let X := orderInterval (π.toEmbedding.trans σ) 0 k
    let Y := orderInterval ((Fin.revPerm.trans π).toEmbedding.trans σ) 0 l
    Disjoint X Y ∧ X ∪ Y = univ.map σ := by
  intro X Y
  constructor
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,he⟩ := mem_map.mp hy
    have he' : j.rev = i := π.injective (σ.injective he)
    have h₁ := (mem_filter.mp hi).2.2
    have h₂ := (mem_filter.mp hj).2.2
    rw [← he',Fin.val_rev] at h₁
    omega
  · rw [← permuted_order_labels σ π]
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨i,_,rfl⟩ := mem_map.mp h
        exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
      · obtain ⟨i,_,rfl⟩ := mem_map.mp h
        exact mem_map.mpr ⟨i.rev,mem_univ _,rfl⟩
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      by_cases hi : i.val < k
      · exact mem_union_left _ (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩)
      · apply mem_union_right
        exact mem_map.mpr ⟨i.rev,mem_filter.mpr ⟨mem_univ _,by rw [Fin.val_rev];omega⟩,
          by simp⟩

end Window.Pairs
