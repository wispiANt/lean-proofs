module

public import Joined.NodeGreedyBounds

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_raw_failure {m N n : ℕ} (A : ArtificialOrder m N n) (F : Row n) (b : ℕ)
    (π : OrderPair m N) (z : ℤ) (hz : nodeRaw A F b π < z) (ht : z ≤ A.hi b) :
    ¬ A.test b (chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
      0 0 (b*A.K) (b*A.g-F.card) z ∪ F) := by
  classical
  intro hp
  have hl : A.lo b ≤ nodeRaw A F b π := (lastPassing_bounds (artificial_clip_ordered A b) _).1
  exact hz.not_ge (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hl.trans_lt hz,ht⟩,hp⟩)))

end Window.Pairs
