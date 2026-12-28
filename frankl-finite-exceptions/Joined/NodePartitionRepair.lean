module

public import Joined.NodeEmbeddedCost
public import Joined.NodeEmbeddedCounts
public import Joined.NodeRepair

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_partition_repair {m N n k l b budget : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K g L : ℕ) (h₀ ε P : ℝ) (D : Family n)
    (hsize : k+l = K+g) (hk : k ≤ K+L)
    (U : RowPair m N) (X : (Fin b → Row m) × (Fin b → Row N))
    (hX : X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2)
    (Y : Fin b → RowPair m N) (hY : ∀ i, Y i ∈ productSlice m N k l ∧ embedParts σ τ (Y i) ∈ D)
    (hres : ∀ i, -ε*P ≤ nodeResidual I c K 1 h₀ (embedParts σ τ (packedRow X i)))
    (he : (∑ i, rowRepairCost (packedRow X i) (Y i)) ≤ budget) :
    nodeRepair I c K g L h₀ ε P D b budget (embedParts σ τ U) := by
  obtain ⟨hu,hv⟩ := mem_product.mp hX
  obtain ⟨hu',hU⟩ := mem_filter.mp hu
  obtain ⟨hv',hV⟩ := mem_filter.mp hv
  obtain ⟨_,huc,hud⟩ := mem_filter.mp hu'
  obtain ⟨_,hvc,hvd⟩ := mem_filter.mp hv'
  have hd (i j : Fin b) : Disjoint ((X.1 i).map σ) ((X.2 j).map τ) :=
    (hout.symm.mono_left hin).mono (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
  refine ⟨fun i => embedParts σ τ (packedRow X i),fun i => embedParts σ τ (Y i),?_,?_,?_,?_⟩
  · intro z
    change rowUnion X.1 = U.1 at hU
    change rowUnion X.2 = U.2 at hV
    rw [embedParts,← hU,← hV]
    simp only [embedParts,packedRow,rowUnion,mem_biUnion,mem_univ,true_and,mem_map,mem_union]
    aesop
  · intro i j hij
    simp only [embedParts,packedRow,disjoint_union_left,disjoint_union_right,disjoint_map]
    exact ⟨⟨hud i j hij,(hd j i).symm⟩,hd i j,hvd i j hij⟩
  · intro i
    have h := node_embedded_counts σ τ I hin hout (packedRow X i) (mem_product.mpr ⟨huc i,hvc i⟩)
    exact ⟨⟨h.1.trans hsize,h.2.le.trans hk,hres i⟩,(hY i).2,
      h.1.trans (node_embedded_counts σ τ I hin hout (Y i) (hY i).1).1.symm⟩
  · exact (sum_le_sum fun i _ => node_embedded_cost σ τ (packedRow X i) (Y i)).trans he

end Window.Pairs
