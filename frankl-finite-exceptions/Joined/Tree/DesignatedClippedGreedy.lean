module

public import Joined.Tree.ActualDesignatedClippedMean
public import Joined.Tree.CompletedMerge
public import Joined.Tree.DesignatedBlocks
public import Joined.Tree.DesignatedClippedBottom
public import Joined.Tree.GreedyOrders
public import Joined.Tree.GroupSizes

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- The ordered bottom block of a designated group realizes the
artificial bottom with the actual free outside capacity. -/
theorem designated_clipped_chain_bottom {m N n b K g M L : ℕ}
    (D : Family n) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hMK : M ≤ K)
    (s u : ℕ) (marks : Fin b → Row n)
    (hf : Disjoint (univ.map σ ∪ univ.map τ) (univ.biUnion marks))
    (hm : Pairwise (fun i j => Disjoint (marks i) (marks j)))
    (hmrow : ∀ i, (marks i).card ≤ g+M) (hcard : (univ.biUnion marks).card ≤ b*g)
    (hI : s+b*(K-M) ≤ m) (hO : u+(b*(g+M)-(univ.biUnion marks).card) ≤ N) :
    designatedClippedPartition D (univ.map σ) (K+g) (K-M) (K+L) marks
      (chainBlock σ τ s u (b*K) (b*g-(univ.biUnion marks).card) (-(b : ℤ)*M) ∪
        univ.biUnion marks) := by
  have hi : (((b*K : ℕ) : ℤ)+(-(b : ℤ)*M)).toNat = b*(K-M) := by
    rw [show ((b*K : ℕ) : ℤ)+(-(b : ℤ)*M) = ((b*(K-M) : ℕ) : ℤ) by
         push_cast [Int.ofNat_sub hMK]; ring, Int.toNat_natCast]
  have hcard' : (univ.biUnion marks).card ≤ b*(g+M) :=
    hcard.trans (Nat.mul_le_mul_left b (Nat.le_add_right g M))
  have ho : (((b*g-(univ.biUnion marks).card : ℕ) : ℤ)-(-(b : ℤ)*M)).toNat =
      b*(g+M)-(univ.biUnion marks).card := by
    rw [show (((b*g-(univ.biUnion marks).card : ℕ) : ℤ)-(-(b : ℤ)*M)) =
        ((b*(g+M)-(univ.biUnion marks).card : ℕ) : ℤ) by push_cast [Int.ofNat_sub hcard,Int.ofNat_sub hcard']; ring,
        Int.toNat_natCast]
  rw [chainBlock,hi,ho]
  have hsub (u j : ℕ) : orderInterval τ u j ⊆ univ.map τ := map_subset_map.mpr (subset_univ _)
  exact designated_clipped_partition_bottom D _ _ _ marks
    (map_subset_map.mpr (subset_univ _)) (hd.symm.mono_left (hsub _ _))
    (hf.symm.mono_right subset_union_left) (hf.symm.mono_right ((hsub _ _).trans subset_union_right))
    hm hmrow (orderInterval_card σ hI) (orderInterval_card τ hO) (by omega) (by omega)

end WindowTree
