module

public import Joined.PrefixConditionalProjection

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 650000

/-- Conditioning on both central rows restricts each order to the two
specified prefix sets. -/
def centralOrderFiber {a : Parameters} (b : Split a) (U : Row b.m) (V : Row b.N) :
    Finset (ChainOrders b) :=
  univ.filter (fun o : ChainOrders b =>
    orderedPrefix o.1 b.K = U ∧ orderedPrefix o.2 b.g = V)

private theorem central_pair_order_fibre {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (U U' : Row b.m) (V V' : Row b.N) (hI : Disjoint U U') (hO : Disjoint V V') :
    (centralDisjointOrders b).filter (fun o =>
      ((orderedPrefix o.1.1 b.K,orderedPrefix o.1.2 b.g),
       (orderedPrefix o.2.1 b.K,orderedPrefix o.2.2 b.g)) = ((U,V),(U',V'))) =
    centralOrderFiber b U V ×ˢ centralOrderFiber b U' V' := by
  have hRow (o : ChainOrders b) : (chainOfOrders o).row 0 =
      rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g) := by
    rw [chain_row_prefix hm]
    simp only [Int.add_zero,Int.sub_zero,Int.toNat_natCast,rank_pair_inside_eq,rank_pair_outside_eq,
      rankPairRow]
  ext o
  simp only [centralDisjointOrders,centralOrderFiber,mem_filter,mem_univ,true_and,
    Prod.mk.injEq,mem_product,hRow,rankPairRow_disjoint_iff b hm,PartDisjoint]
  constructor
  · exact And.right
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨by simpa only [h₁,h₃] using hI,by simpa only [h₂,h₄] using hO⟩,⟨h₁,h₂⟩,h₃,h₄⟩

/-- The full conditioned experiment can be sampled by revealing its
aggregate, choosing the labelled split and completing the two orders
independently above that split. -/
theorem central_pair_conditional_mean {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (F : ChainOrders b → ChainOrders b → ℝ) :
    (𝔼 o ∈ centralDisjointOrders b, F o.1 o.2) =
    𝔼 A ∈ slice b.m (b.K+b.K), 𝔼 B ∈ slice b.N (b.g+b.g),
      𝔼 U ∈ A.powersetCard b.K, 𝔼 V ∈ B.powersetCard b.g,
      𝔼 p ∈ centralOrderFiber b U V, 𝔼 q ∈ centralOrderFiber b (A \ U) (B \ V), F p q := by
  classical
  let p (o : ChainOrders b) := (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g)
  let g (o : ChainOrders b × ChainOrders b) := (p o.1,p o.2)
  let T := slice b.m b.K ×ˢ slice b.N b.g
  let D := (T ×ˢ T).filter (fun z => Disjoint z.1.1 z.2.1 ∧ Disjoint z.1.2 z.2.2)
  have hRow (o : ChainOrders b) : (chainOfOrders o).row 0 = rankPairRow b hm (p o) := by
    rw [chain_row_prefix hm]
    simp [p,rankPairRow,rank_pair_inside_eq,rank_pair_outside_eq]
  have hD : centralDisjointOrders b = univ.filter
      (fun o : ChainOrders b × ChainOrders b => Disjoint (g o).1.1 (g o).2.1 ∧
        Disjoint (g o).1.2 (g o).2.2) := by
    ext o
    simp [centralDisjointOrders,hRow,rankPairRow_disjoint_iff b hm,PartDisjoint,g]
  have hOne (G : Row b.m × Row b.N → ℝ) : (𝔼 o : ChainOrders b, G (p o)) = 𝔼 X ∈ T, G X := by
    rw [← univ_product_univ,show T = slice b.m b.K ×ˢ slice b.N b.g from rfl,expect_product,expect_product]
    calc
      _ = 𝔼 e : Equiv.Perm (Fin b.m), 𝔼 V ∈ slice b.N b.g, G (orderedPrefix e b.K,V) :=
        expect_congr rfl (fun e _ => uniform_order_prefix (by omega) (fun V => G (orderedPrefix e b.K,V)))
      _ = _ := uniform_order_prefix (by omega) (fun U => 𝔼 V ∈ slice b.N b.g, G (U,V))
  have hLaw₀ (G : (Row b.m × Row b.N) × (Row b.m × Row b.N) → ℝ) :
      (𝔼 o : ChainOrders b × ChainOrders b, G (g o)) = 𝔼 X ∈ T ×ˢ T, G X := by
    rw [← univ_product_univ,expect_product,expect_product]
    calc
      _ = 𝔼 u : ChainOrders b, 𝔼 V ∈ T, G (p u,V) :=
        expect_congr rfl (fun u _ => hOne (fun V => G (p u,V)))
      _ = _ := hOne (fun U => 𝔼 V ∈ T, G (U,V))
  have hLaw (G : (Row b.m × Row b.N) × (Row b.m × Row b.N) → ℝ) :
      (𝔼 o ∈ centralDisjointOrders b, G (g o)) = 𝔼 X ∈ D, G X := by
    rw [hD]
    exact uniform_expect_filter_map univ (T ×ˢ T) g hLaw₀
      (fun z => Disjoint z.1.1 z.2.1 ∧ Disjoint z.1.2 z.2.2) G
  have hMap (o : ChainOrders b × ChainOrders b) (ho : o ∈ centralDisjointOrders b) :
      g o ∈ D := by
    have hp (o : ChainOrders b) : p o ∈ T :=
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card o.1 (by omega)⟩,
        mem_powersetCard.mpr ⟨subset_univ _,prefix_permutation_card o.2 (by omega)⟩⟩
    have hFilt : o ∈ univ.filter (fun o : ChainOrders b × ChainOrders b =>
        Disjoint (g o).1.1 (g o).2.1 ∧ Disjoint (g o).1.2 (g o).2.2) := hD ▸ ho
    have hDis := (mem_filter.mp hFilt).2
    change g o ∈ (T ×ˢ T).filter (fun z => Disjoint z.1.1 z.2.1 ∧ Disjoint z.1.2 z.2.2)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp o.1,hp o.2⟩,hDis⟩
  rw [uniform_fiber_conditional_mean (centralDisjointOrders b) D g hMap hLaw (fun o => F o.1 o.2),
    ← hLaw]
  rw [central_pair_aggregate_disintegration hm hI hO (fun U V U' V' =>
    𝔼 o ∈ (centralDisjointOrders b).filter (fun o => g o = ((U,V),(U',V'))), F o.1 o.2)]
  apply expect_congr (s := slice b.m (b.K+b.K)) rfl
  intro A _
  apply expect_congr (s := slice b.N (b.g+b.g)) rfl
  intro B _
  apply expect_congr (s := A.powersetCard b.K) rfl
  intro U _
  apply expect_congr (s := B.powersetCard b.g) rfl
  intro V _
  change (𝔼 o ∈ (centralDisjointOrders b).filter (fun o =>
      ((orderedPrefix o.1.1 b.K,orderedPrefix o.1.2 b.g),
        (orderedPrefix o.2.1 b.K,orderedPrefix o.2.2 b.g)) = ((U,V),(A \ U,B \ V))), F o.1 o.2) = _
  rw [central_pair_order_fibre hm U (A \ U) V (B \ V) disjoint_sdiff disjoint_sdiff,expect_product]

end WindowRanks
