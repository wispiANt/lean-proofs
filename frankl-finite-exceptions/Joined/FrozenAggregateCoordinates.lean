module

public import Joined.PairCutoffLaws
public import Joined.PairPoolEncoding

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The two-row aggregate of a specified offset is exactly a
product of its two fixed-size label slices. -/
theorem frozen_aggregate_rank_expectation {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (z : ℤ) (hsize : k+l = a.d+a.d)
    (hoff : (k : ℤ) = 2*(b.K : ℤ)+z) (F : Row a.n → ℝ) :
    (𝔼 A ∈ aggregateRank b z, F A) =
      𝔼 U ∈ slice b.m k, 𝔼 V ∈ slice b.N l, F (rankPairRow b hm (U,V)) := by
  have hMem (X : RowPair b.m b.N) :
      X ∈ slice b.m k ×ˢ slice b.N l ↔ rankPairRow b hm X ∈ aggregateRank b z := by
    let I := initialSegment a.n b.m
    have hI : prefixCount b.m (rankPairRow b hm X) = X.1.card := by
      rw [prefixCount,rankPairRow_inside,card_map]
    have hO : (rankPairRow b hm X \ I).card = X.2.card := by
      rw [rankPairRow_outside,card_map]
    have hTotal : (rankPairRow b hm X).card = X.1.card+X.2.card := by
      have h := card_sdiff_add_card_inter (rankPairRow b hm X) I
      change (rankPairRow b hm X \ I).card+prefixCount b.m (rankPairRow b hm X) = _ at h
      rw [hI,hO,add_comm] at h
      exact h.symm
    simp only [aggregateRank,mem_filter,Window.slice,mem_powersetCard,subset_univ,true_and,
      mem_product,hI,hTotal,← hoff,Nat.cast_inj]
    omega
  have h := expect_equiv (rankPairEquiv b hm) hMem (fun X _ => rfl)
    (f := fun X => F (rankPairRow b hm X)) (g := F)
  rw [expect_product] at h
  exact h.symm

/-- Embedding a frozen subset in increasing order uses the same
positions as ordering its mapped labels in the original population. -/
theorem frozen_order_embedding_maps {m n k : ℕ} (e : Fin m ↪ Fin n)
    (he : StrictMono e) (U : Row m) (hU : U.card = k) :
    ((U.map e).orderEmbOfFin ((card_map e).trans hU)).toEmbedding =
      (U.orderEmbOfFin hU).toEmbedding.trans e := by
  apply Function.Embedding.ext
  intro i
  exact (congrFun (orderEmbOfFin_unique ((card_map e).trans hU)
    (fun j => mem_map.mpr ⟨U.orderEmbOfFin hU j,U.orderEmbOfFin_mem hU j,rfl⟩)
    (he.comp (U.orderEmbOfFin hU).strictMono)) i).symm

end WindowRanks
