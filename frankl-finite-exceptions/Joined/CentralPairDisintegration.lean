module

public import Joined.DisjointCentralPrefix
public import Joined.FrozenSplitProductLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The two central slices in the conditioned independent orders
disintegrate as uniform aggregates and uniform labelled splits. -/
theorem central_pair_aggregate_disintegration {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (G : Row b.m → Row b.N → Row b.m → Row b.N → ℝ) :
    (𝔼 o ∈ centralDisjointOrders b,
      G (orderedPrefix o.1.1 b.K) (orderedPrefix o.1.2 b.g)
        (orderedPrefix o.2.1 b.K) (orderedPrefix o.2.2 b.g)) =
    𝔼 A ∈ slice b.m (b.K+b.K), 𝔼 B ∈ slice b.N (b.g+b.g),
      𝔼 U ∈ A.powersetCard b.K, 𝔼 V ∈ B.powersetCard b.g, G U V (A \ U) (B \ V) := by
  classical
  let S := (univ : Finset (Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.m))).filter
    (fun p => Disjoint (orderedPrefix p.1 b.K) (orderedPrefix p.2 b.K))
  let T := (univ : Finset (Equiv.Perm (Fin b.N) × Equiv.Perm (Fin b.N))).filter
    (fun p => Disjoint (orderedPrefix p.1 b.g) (orderedPrefix p.2 b.g))
  let e := Equiv.prodProdProdComm (Equiv.Perm (Fin b.m)) (Equiv.Perm (Fin b.N))
    (Equiv.Perm (Fin b.m)) (Equiv.Perm (Fin b.N))
  have hRow (o : ChainOrders b) : (chainOfOrders o).row 0 =
      rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g) := by
    rw [chain_row_prefix hm]
    simp only [Int.add_zero,Int.sub_zero,Int.toNat_natCast,rank_pair_inside_eq,rank_pair_outside_eq,
      rankPairRow]
  have hSet (o : ChainOrders b × ChainOrders b) :
      o ∈ centralDisjointOrders b ↔ e o ∈ S ×ˢ T := by
    simp only [centralDisjointOrders,mem_filter,mem_univ,true_and,hRow,
      rankPairRow_disjoint_iff b hm,PartDisjoint,S,T,e,Equiv.prodProdProdComm,Equiv.coe_fn_mk,mem_product]
  let F (o : ChainOrders b × ChainOrders b) :=
    G (orderedPrefix o.1.1 b.K) (orderedPrefix o.1.2 b.g)
      (orderedPrefix o.2.1 b.K) (orderedPrefix o.2.2 b.g)
  let F' (o : (Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.m)) ×
      (Equiv.Perm (Fin b.N) × Equiv.Perm (Fin b.N))) :=
    G (orderedPrefix o.1.1 b.K) (orderedPrefix o.2.1 b.g)
      (orderedPrefix o.1.2 b.K) (orderedPrefix o.2.2 b.g)
  have hOrders : (𝔼 o ∈ centralDisjointOrders b, F o) = 𝔼 o ∈ S ×ˢ T, F' o :=
    expect_equiv e hSet (fun _ _ => rfl)
  change (𝔼 o ∈ centralDisjointOrders b, F o) = _
  rw [hOrders,expect_product]
  simp only [S,T,F']
  have hOutside (p : Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.m)) :=
    disjoint_order_prefix_law hO (fun V V' =>
      G (orderedPrefix p.1 b.K) V (orderedPrefix p.2 b.K) V')
  rw [expect_congr rfl (fun p _ => hOutside p)]
  rw [disjoint_order_prefix_law hI (fun U U' =>
    𝔼 V ∈ slice b.N b.g, 𝔼 V' ∈ Vᶜ.powersetCard b.g, G U V U' V')]
  have H (U : Row b.m) :
      (𝔼 U' ∈ Uᶜ.powersetCard b.K, 𝔼 V ∈ slice b.N b.g,
        𝔼 V' ∈ Vᶜ.powersetCard b.g, G U V U' V') =
      𝔼 V ∈ slice b.N b.g, 𝔼 U' ∈ Uᶜ.powersetCard b.K,
        𝔼 V' ∈ Vᶜ.powersetCard b.g, G U V U' V' := expect_comm _ _ _
  rw [expect_congr rfl (fun U _ => H U),frozen_split_product_disintegration]

end WindowRanks
