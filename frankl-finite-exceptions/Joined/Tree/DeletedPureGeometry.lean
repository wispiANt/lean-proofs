module

public import Joined.Tree.DeletedOrderDensity
public import Joined.Tree.PureTreeGeometry

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- Deleting the first d labels really gives an increasing inside
order of length m-d, and the outside order is unchanged. The
failure density at each valid rank is at most its original value. -/
theorem deleted_pure_order_geometry {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (F : Family a.n) (hF : Admissible a F) (hshift : Shifted F) (d : ℕ) (hd : d ≤ v.m)
    (L M J q : ℕ) :
    ∃ A : CompletedOrderData (v.m-d) v.N a.n,
      A.family = F ∧ A.K = v.K ∧ A.g = v.g ∧ A.L = L ∧ A.M = M ∧ A.J = J ∧ A.q = q ∧
      StrictMono A.inside ∧ StrictMono A.outside ∧
      Disjoint (univ.map A.inside) (univ.map A.outside) ∧
      (∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) ∧
      univ \ ((univ.map A.inside) ∪ (univ.map A.outside)) = initialSegment a.n d ∧
      A.outside = rankPairOutside v hm ∧
      univ.map (rankPairInside v hm) = univ.map A.inside ∪ initialSegment a.n d ∧
      Disjoint (initialSegment a.n d) (univ.map A.inside) ∧
      (∀ x ∈ initialSegment a.n d, ∀ y ∈ univ.map A.inside, x < y) ∧
      ∀ l : ℕ, l ≤ v.K → v.K ≤ a.d → v.K-l ≤ v.m-d → v.g+l ≤ v.N →
        density (productSlice (v.m-d) v.N (v.K-l) (v.g+l))
          (· ∉ acceptedProductSlice A.inside A.outside F (v.K-l) (v.g+l)) ≤ v.reject F l := by
  classical
  let I := initialSegment a.n v.m
  let D := initialSegment a.n d
  let S := I \ D
  have hDI : D ⊆ I := by
    intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,h.trans_le hd⟩
  have hS : S.card = v.m-d := by
    rw [card_sdiff_of_subset hDI,card_initialSegment hm,card_initialSegment (hd.trans hm)]
  let σ := (S.orderEmbOfFin hS).toEmbedding
  let τ := rankPairOutside v hm
  let A : CompletedOrderData (v.m-d) v.N a.n := ⟨σ,τ,F,v.K,v.g,L,M,J,q⟩
  obtain ⟨hI,hO,_,hτ,hdj,hsep,_⟩ := pure_tree_label_parts v hm
  have hs : univ.map σ = S := map_orderEmbOfFin_univ ..
  have hσ : StrictMono σ := (Finset.orderEmbOfFin _ _).strictMono
  have hsI : univ.map σ ⊆ univ.map (rankPairInside v hm) := by
    rw [hs,hI]
    exact sdiff_subset
  have hsplit : univ.map (rankPairInside v hm) = univ.map σ ∪ D := by
    rw [hs,hI]
    exact (sdiff_union_of_subset hDI).symm
  have hDdis : Disjoint D (univ.map σ) := by
    rw [hs]
    exact disjoint_sdiff
  have hmin : ∀ x ∈ D, ∀ y ∈ univ.map σ, x < y := by
    rw [hs]
    intro x hx y hy
    have h₁ : x.val < d := (mem_filter.mp hx).2
    have h₂ : d ≤ y.val := by
      apply Nat.le_of_not_gt
      intro h
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact h₁.trans_le h₂
  refine ⟨A,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hσ,hτ,hdj.mono_left hsI,?_,?_,rfl,hsplit,hDdis,hmin,?_⟩
  · exact fun x hx y hy => hsep x (hsI hx) y hy
  · change univ \ ((univ.map σ) ∪ (univ.map τ)) = D
    rw [hs,hO]
    ext x
    simp only [S,mem_sdiff,mem_univ,true_and,mem_union,mem_compl]
    have h := @hDI x
    tauto
  · intro l hl hK hk hg
    have hK'g : v.K-l+(v.g+l) = a.d := by unfold Split.g; omega
    exact (deleted_order_rejection_le (rankPairInside v hm) σ τ D F hshift
      (fun X hX => (hF.1 X hX).trans hK'g.symm) hsplit hDdis hdj hmin hk hg).trans_eq
        (bad_pool_rank_rejection v hm hK F l hl)

end WindowTree
