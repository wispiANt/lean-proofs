module

public import Joined.Tree.ClippedGroupMean
public import Joined.Tree.OrderedClippedMergerMean

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- Below the first completed group the actual clipped tests incur
a local mean cost of at most 230 M²/K per row. This bound uses only
the relative widths in the two parts. -/
theorem actual_clipped_merger_mean {m N n r a b : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) :
    (𝔼 π, (A.clippedCutoff a π : ℝ))+(𝔼 π, (A.clippedCutoff b π : ℝ)) ≤
      (𝔼 π, (A.initialGreedy a b π : ℝ))+
        ((a+b : ℕ) : ℝ)*(230*(A.M : ℝ)^2/A.K) := by
  let test k := clippedPartition A.family (univ.map A.inside) k
    (A.K+A.g) (A.K-A.M) (A.K+A.L)
  have hm := ordered_clipped_merger_mean A.inside A.outside test ha hb hK hab hba hrows
    hLM hMK hMg hI hO
  specialize hm (fun π k s u hfit z t hz hzt hth hp => ?_)
  · let σ := π.1.toEmbedding.trans A.inside
    let τ := π.2.toEmbedding.trans A.outside
    have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
    have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
    have hd' : Disjoint (univ.map σ) (univ.map τ) := by simpa only [hσ,hτ] using hd
    have hs' : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by simpa only [hσ,hτ] using hsep
    have hn := clipped_chainBlock_nesting (b := k) (K := A.K) (g := A.g) (L := A.L)
      σ τ hd' hs' hD (by omega : A.M ≤ A.K) s u hfit z t hz.le hzt hth
    simp only [hσ] at hn
    exact hn hp
  · simpa only [test,chainBlock_zero,CompletedOrderData.clippedCutoff,CompletedOrderData.pool,
      CompletedOrderData.initialGreedy,CompletedOrderData.lo,CompletedOrderData.hi] using hm

end WindowTree
