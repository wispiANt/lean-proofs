module

public import Joined.NodeBlockCounts
public import Joined.NodeGreedyBounds

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_capped_passing {m N n : ℕ} (A : ArtificialOrder m N n) (I F : Row n)
    (hin : univ.map A.inside ⊆ I) (hout : Disjoint (univ.map A.outside ∪ F) I)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) F)
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : A.Valid) (b s u : ℕ) (hk : A.M ≤ A.K) (hf : F.card ≤ b*A.g)
    (hbot : ∀ X, (X ∩ I).card ≤ b*(A.K-A.M) → A.test b X)
    (π : OrderPair m N) (p : AdjacentRankCap) (coin : Bool)
    (hfit : ∀ z ∈ Icc (A.lo b) (A.hi b),
      0 ≤ ((b*A.K:ℕ):ℤ)+z ∧ (s:ℤ)+((b*A.K:ℕ):ℤ)+z ≤ m ∧
      0 ≤ ((b*A.g-F.card:ℕ):ℤ)-z ∧ (u:ℤ)+((b*A.g-F.card:ℕ):ℤ)-z ≤ N)
    (z : ℤ) (hz : A.lo b ≤ z) (hp : z ≤ artificialCappedBlock A F b p coin π s u) :
    let X := chainBlock (π.1.toEmbedding.trans A.inside) (π.2.toEmbedding.trans A.outside)
      s u (b*A.K) (b*A.g-F.card) z ∪ F
    (X.card = b*(A.K+A.g) ∧ (X ∩ I).card ∈ Icc (b*(A.K-A.M)) (b*(A.K+A.L))) ∧
    ((X ∩ I).card:ℤ) = ((b*A.K:ℕ):ℤ)+z ∧ A.test b X := by
  intro X
  let σ := π.1.toEmbedding.trans A.inside
  let τ := π.2.toEmbedding.trans A.outside
  have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
  have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
  have hd : Disjoint (univ.map A.inside) (univ.map A.outside) :=
    (disjoint_union_left.mp hout).1.symm.mono_left hin
  have ht := hp.trans (artificial_capped_block_bounds A F b p coin π s u).2
  obtain ⟨hc,hi⟩ := node_block_counts σ τ I F (by rwa [hσ]) (by rwa [hτ])
    (by rw [hτ]; exact hfree.mono_left subset_union_right) b A.K A.g s u z hf
    (hfit z (mem_Icc.mpr ⟨hz,ht⟩))
  change ((X ∩ I).card:ℤ) = _ at hi
  have hl : ((b*(A.K-A.M):ℕ):ℤ) = ((b*A.K:ℕ):ℤ) + A.lo b := by
    unfold ArtificialOrder.lo
    rw [Nat.cast_mul,Nat.cast_sub hk]
    push_cast
    ring
  have hh : ((b*(A.K+A.L):ℕ):ℤ) = ((b*A.K:ℕ):ℤ) + A.hi b := by
    unfold ArtificialOrder.hi
    push_cast
    ring
  refine ⟨⟨hc,mem_Icc.mpr (by omega)⟩,hi,?_⟩
  rcases hz.eq_or_lt with h|h
  · exact hbot X (by omega)
  have hn := artificial_chainBlock_nesting (rows := b) (K := b*A.K) (g := b*A.g-F.card)
    σ τ (by rwa [hσ,hτ]) (by rwa [hσ,hτ]) hσ hD F (by rwa [hσ,hτ]) s u (A.lo b) (A.hi b)
    (fun t h => hfit t (Ioc_subset_Icc_self h))
  exact (lastPassing_survival _ (mem_Ioc.mpr ⟨h,ht⟩) hn).mp (le_trans hp (min_le_left ..))

end Window.Pairs
