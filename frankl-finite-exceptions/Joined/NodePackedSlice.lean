module

public import Joined.Tree.EmbeddedBadPool

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_packed_slice {m N b k l : ℕ} (U : RowPair m N)
    (X : (Fin b → Row m) × (Fin b → Row N))
    (hX : X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2) (i : Fin b) :
    packedRow X i ∈ productSlice m N k l := by
  obtain ⟨hu,hv⟩ := mem_product.mp hX
  exact mem_product.mpr ⟨(mem_filter.mp (mem_filter.mp hu).1).2.1 i,
    (mem_filter.mp (mem_filter.mp hv).1).2.1 i⟩

end Window.Pairs
