module

public import Joined.Tree.ActualCutoffMean
public import Joined.Tree.ClippedSingleRow
public import Joined.Tree.RankCapCutoff

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The two-part order parameters at an actual split, retaining the
same increasing order embeddings as the verified rank densities. -/
noncomputable def clippedOrderData {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (D : Family a.n) (L M J q : ℕ) : CompletedOrderData v.m v.N a.n :=
  ⟨rankPairInside v hm,rankPairOutside v hm,D,v.K,v.g,L,M,J,q⟩

/-- The leaf mean used by the actual merger tree is the signed rank
sum entering the rejection recurrence. -/
theorem split_clipped_leaf_mean {a : Parameters} (v : Split a) (hm : v.m ≤ a.n) (hK : v.K ≤ a.d)
    (D : Family a.n) (hD : Admissible a D) (hs : Shifted D)
    (L M J q : ℕ) (hM : M ≤ v.K) (hg : L ≤ v.g)
    (hI : v.K+L ≤ v.m) (hO : v.g+M ≤ v.N) :
    (𝔼 π, ((clippedOrderData v hm D L M J q).clippedCutoff 1 π : ℝ)) =
      (∑ i ∈ range L, v.p D (i+1 : ℕ))-(∑ i ∈ range M, v.reject D i) := by
  let A := clippedOrderData v hm D L M J q
  have hd : Disjoint (univ.map A.inside) (univ.map A.outside) := by
    have hi : univ.map A.inside = initialSegment a.n v.m := map_orderEmbOfFin_univ _ _
    have ho : univ.map A.outside = (initialSegment a.n v.m)ᶜ := map_orderEmbOfFin_univ _ _
    rw [hi,ho]
    exact disjoint_compl_right
  have hsize (z : ℤ) (hz : z ∈ Ioc (-(M : ℤ)) (L : ℤ)) :
      0 ≤ (v.K : ℤ)+z ∧ (v.K : ℤ)+z ≤ v.m ∧ 0 ≤ (v.g : ℤ)-z ∧ (v.g : ℤ)-z ≤ v.N := by
    have h := mem_Ioc.mp hz
    omega
  have he (π : OrderPair v.m v.N) :
      A.clippedCutoff 1 π = lastPassing (-(M : ℤ)) L (fun z =>
        chainPool (π.1.toEmbedding.trans (rankPairInside v hm))
          (π.2.toEmbedding.trans (rankPairOutside v hm)) v.K v.g z ∈ D) := by
    let σ := π.1.toEmbedding.trans A.inside
    let τ := π.2.toEmbedding.trans A.outside
    have hσ : univ.map σ = univ.map A.inside := permuted_order_labels _ _
    have hτ : univ.map τ = univ.map A.outside := permuted_order_labels _ _
    have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hσ,hτ]
    have hD' (X : Row a.n) (hX : X ∈ D) : X.card = v.K+v.g := by
      have h := hD.1 X hX
      dsimp only [Split.g]
      omega
    simp only [A,clippedOrderData,CompletedOrderData.clippedCutoff,CompletedOrderData.lo,
      CompletedOrderData.hi,Nat.cast_one,neg_one_mul,one_mul,CompletedOrderData.pool]
    apply lastPassing_congr_active
    intro z hz
    have hh := hsize z hz
    have h := clipped_single_prefix_above_bottom D hD' σ τ hd' hM z hz hh.2.1 hh.2.2.2 hg
    rw [hσ] at h
    exact h
  change (𝔼 π, (A.clippedCutoff 1 π : ℝ)) = _
  simp only [he]
  exact actual_shifted_single_cutoff_mean v hm hK D hs M L hsize

end WindowTree
