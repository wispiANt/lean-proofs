module

public import Joined.PrefixResizeLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The conditional population of a prefix at a new rank. -/
def prefixResizeRows {n : ℕ} (k l : ℕ) (X : Row n) : Finset (Row n) :=
  if k ≤ l then (slice n l).filter (X ⊆ ·) else X.powersetCard l

/-- Conditioned on a central row, its inside and outside rank
continuations independently grow or shrink in their two populations. -/
theorem central_order_fiber_rank_law {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (i : ℤ) (hk : b.K ≤ b.m) (hl : b.g ≤ b.N)
    (hI : ((b.K : ℤ)+i).toNat ≤ b.m) (hO : ((b.g : ℤ)-i).toNat ≤ b.N)
    (U : Row b.m) (V : Row b.N) (hU : U.card = b.K) (hV : V.card = b.g)
    (F : Row a.n → ℝ) :
    (𝔼 o ∈ centralOrderFiber b U V, F ((chainOfOrders o).row i)) =
      𝔼 A ∈ prefixResizeRows b.K ((b.K : ℤ)+i).toNat U,
        𝔼 B ∈ prefixResizeRows b.g ((b.g : ℤ)-i).toNat V, F (rankPairRow b hm (A,B)) := by
  let S := univ.filter (fun p : Equiv.Perm (Fin b.m) => orderedPrefix p b.K = U)
  let T := univ.filter (fun q : Equiv.Perm (Fin b.N) => orderedPrefix q b.g = V)
  have hST : centralOrderFiber b U V = S ×ˢ T := by
    ext o
    simp only [centralOrderFiber,S,T,mem_filter,mem_product,mem_univ,true_and]
  rw [hST,expect_product]
  simp_rw [chain_row_as_rank_pair hm]
  let k := ((b.K : ℤ)+i).toNat
  let l := ((b.g : ℤ)-i).toNat
  have hPartO (p : Equiv.Perm (Fin b.m)) :
      (𝔼 q ∈ T, F (rankPairRow b hm (orderedPrefix p k,orderedPrefix q l))) =
        𝔼 B ∈ prefixResizeRows b.g l V, F (rankPairRow b hm (orderedPrefix p k,B)) := by
    unfold prefixResizeRows
    have H := order_prefix_resize_uniform (l := l) hl hO V hV
      (fun B => F (rankPairRow b hm (orderedPrefix p k,B)))
    by_cases h : b.g ≤ l
    · simpa only [if_pos h] using H
    · simpa only [if_neg h] using H
  change (𝔼 p ∈ S, 𝔼 q ∈ T, F (rankPairRow b hm (orderedPrefix p k,orderedPrefix q l))) = _
  rw [expect_congr rfl (fun p _ => hPartO p)]
  let G (A : Row b.m) := 𝔼 B ∈ prefixResizeRows b.g l V, F (rankPairRow b hm (A,B))
  change (𝔼 p ∈ S, G (orderedPrefix p k)) = 𝔼 A ∈ prefixResizeRows b.K k U, G A
  have H := order_prefix_resize_uniform (l := k) hk hI U hU G
  unfold prefixResizeRows
  by_cases h : b.K ≤ k
  · simpa only [if_pos h] using H
  · simpa only [if_neg h] using H

end WindowRanks
