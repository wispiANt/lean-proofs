module

public import Joined.Tree.DeletedPureGeometry
public import Joined.Tree.LastPassing

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The fixed-rank completed pool read agrees with the density on the
embedded product slice. This also applies to the reduced inside order. -/
theorem embedded_order_rank_rejection {n m N k l : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (F : Family n) (hk : k ≤ m) (hl : l ≤ N) :
    (𝔼 π : OrderPair m N,
      if (orderPrefix (π.1.toEmbedding.trans σ) k ∪ orderPrefix (π.2.toEmbedding.trans τ) l) ∉ F
      then (1 : ℝ) else 0) =
      density (productSlice m N k l) (· ∉ acceptedProductSlice σ τ F k l) := by
  let P (X : Row m) (Y : Row N) := if embedParts σ τ (X,Y) ∉ F then (1 : ℝ) else 0
  have hleft : (𝔼 π : OrderPair m N,
      if (orderPrefix (π.1.toEmbedding.trans σ) k ∪ orderPrefix (π.2.toEmbedding.trans τ) l) ∉ F
      then (1 : ℝ) else 0) =
      𝔼 X ∈ slice m k, 𝔼 Y ∈ slice N l, P X Y := by
    simp only [← univ_product_univ,expect_product,orderPrefix,← map_map]
    change (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
      P (orderPrefix π.toEmbedding k) (orderPrefix ρ.toEmbedding l)) = _
    simp_rw [ordered_prefix_expect_slice hl]
    exact ordered_prefix_expect_slice hk (fun X => 𝔼 Y ∈ slice N l, P X Y)
  rw [hleft,← expect_product']
  unfold density
  change (𝔼 X ∈ productSlice m N k l, P X.1 X.2) = _
  rw [expect_eq_sum_div_card]
  have he (X : RowPair m N) (hX : X ∈ productSlice m N k l) :
      P X.1 X.2 = if X ∉ acceptedProductSlice σ τ F k l then (1 : ℝ) else 0 := by
    simp only [P,acceptedProductSlice,mem_filter,hX,true_and]
  rw [sum_congr rfl he,← sum_filter]
  simp

/-- Under deletion, the surviving counts at one negative offset still
have the exact two-part rank sizes and compare to the original rank
rejection. -/
theorem deleted_pure_rank_rejection {a : Parameters} (v : Split a) (hm : v.m ≤ a.n)
    (F : Family a.n) (hF : Admissible a F) (hshift : Shifted F) (d : ℕ) (hd : d ≤ v.m)
    (L M J q : ℕ) :
    ∃ A : CompletedOrderData (v.m-d) v.N a.n,
      A.family = F ∧ A.K = v.K ∧ A.g = v.g ∧ A.L = L ∧ A.M = M ∧ A.J = J ∧ A.q = q ∧
      StrictMono A.inside ∧ StrictMono A.outside ∧
      Disjoint (univ.map A.inside) (univ.map A.outside) ∧
      (∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) ∧
      univ \ ((univ.map A.inside) ∪ (univ.map A.outside)) = initialSegment a.n d ∧
      ∀ l : ℕ, l ≤ v.K → v.K ≤ a.d → v.K-l ≤ v.m-d → v.g+l ≤ v.N →
        (𝔼 π : OrderPair (v.m-d) v.N, if A.pool 1 π (-(l : ℤ)) ∉ F then (1 : ℝ) else 0) ≤ v.reject F l := by
  obtain ⟨A,hAF,hAK,hAg,hAL,hAM,hAJ,hAq,hσ,hτ,hdis,hsep,hcover,_,_,_,_,hprob⟩ :=
    deleted_pure_order_geometry v hm F hF hshift d hd L M J q
  refine ⟨A,hAF,hAK,hAg,hAL,hAM,hAJ,hAq,hσ,hτ,hdis,hsep,hcover,?_⟩
  intro l hl hk hi ho
  have h₁ : ((v.K : ℤ)-l).toNat = v.K-l := by omega
  have h₂ : ((v.g : ℤ)-(-(l : ℤ))).toNat = v.g+l := by omega
  simp only [CompletedOrderData.pool,one_mul,hAK,hAg,chainPool,← sub_eq_add_neg,h₁,h₂]
  exact (embedded_order_rank_rejection A.inside A.outside F hi ho).trans_le (hprob l hl hk hi ho)

end WindowTree
