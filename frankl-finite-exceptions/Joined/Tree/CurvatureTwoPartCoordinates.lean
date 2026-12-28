module

public import Joined.PrefixConditionalProjection
public import Joined.Tree.CurvatureActualAggregateWeight
public import Joined.Tree.CurvatureCutoffMass
public import Joined.Tree.CurvatureUnionProjectionActual

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- The dependent product over two parts has the usual iterated
counting expectation, including when either slice is empty. -/
theorem curvature_pi_two_expect {α : Fin 2 → Type*} [∀ i, DecidableEq (α i)]
    (S : (i : Fin 2) → Finset (α i)) (F : ((i : Fin 2) → α i) → ℝ) :
    (𝔼 p ∈ Fintype.piFinset S, F p) =
      𝔼 x ∈ S 0, 𝔼 y ∈ S 1, F ((piFinTwoEquiv α).symm (x,y)) := by
  let e := piFinTwoEquiv α
  have H := expect_equiv (s := S 0 ×ˢ S 1) (t := Fintype.piFinset S) e.symm
    (fun p : α 0 × α 1 => by
      rw [mem_product,Fintype.mem_piFinset (t := S)]
      constructor
      · intro hp i
        fin_cases i
        · exact hp.1
        · exact hp.2
      · intro hp
        exact ⟨hp 0,hp 1⟩)
    (fun _ _ => rfl)
    (f := fun p => F (e.symm p)) (g := F)
  rw [expect_product] at H
  exact H.symm

theorem curvature_pi_two_expect_product {α : Fin 2 → Type*} [∀ i, DecidableEq (α i)]
    (S : (i : Fin 2) → Finset (α i)) (F : α 0 → α 1 → ℝ) :
    (𝔼 p ∈ Fintype.piFinset S, F (p 0) (p 1)) = 𝔼 x ∈ S 0, 𝔼 y ∈ S 1, F x y :=
  curvature_pi_two_expect S (fun p => F (p 0) (p 1))

/-- Convert the central score under the private cutoff law to
two independent uniform slices. -/
theorem curvature_private_central_test {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI : b.K ≤ b.m) (hO : b.g ≤ b.N) (F : Row a.n → ℝ) :
    f.average (fun o _ => F ((chainOfOrders o).row 0)) =
      𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, F (rankPairRow b hm (U,V)) := by
  unfold PrivateRankTests.average Window.expectation
  rw [← expect_eq_sum_div_card]
  simp only [← sum_mul,hf.2.1,one_mul,chain_row_as_rank_pair hm,Int.add_zero,Int.sub_zero,Int.toNat_natCast]
  change (𝔼 o : Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N),
    F (rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g))) = _
  rw [← univ_product_univ,expect_product]
  have he (p : Equiv.Perm (Fin b.m)) :
      (𝔼 q : Equiv.Perm (Fin b.N), F (rankPairRow b hm (orderedPrefix p b.K,orderedPrefix q b.g))) =
        𝔼 V ∈ slice b.N b.g,F (rankPairRow b hm (orderedPrefix p b.K,V)) :=
    uniform_order_prefix hO (fun V => F (rankPairRow b hm (orderedPrefix p b.K,V)))
  simp only [he]
  exact uniform_order_prefix hI (fun U => 𝔼 V ∈ slice b.N b.g, F (rankPairRow b hm (U,V)))

/-- A function of the two central row coordinates has the corresponding
conditional mean under the one-row cutoff experiment. -/
theorem curvature_private_central_coordinates {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI : b.K ≤ b.m) (hO : b.g ≤ b.N) (F : Row b.m → Row b.N → ℝ) :
    f.average (fun o _ => F (orderedPrefix o.1 b.K) (orderedPrefix o.2 b.g)) =
      𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, F U V := by
  unfold PrivateRankTests.average Window.expectation
  rw [← expect_eq_sum_div_card]
  simp only [← sum_mul,hf.2.1,one_mul]
  change (𝔼 o : Equiv.Perm (Fin b.m) × Equiv.Perm (Fin b.N),
    F (orderedPrefix o.1 b.K) (orderedPrefix o.2 b.g)) = _
  rw [← univ_product_univ,expect_product]
  have he (p : Equiv.Perm (Fin b.m)) := uniform_order_prefix hO (F (orderedPrefix p b.K))
  simp only [he]
  exact uniform_order_prefix hI (fun U => 𝔼 V ∈ slice b.N b.g, F U V)

/-- Functions of the free aggregate's two part coordinates have
the uniform aggregate-slice marginal in the true disjoint pair. -/
theorem curvature_pair_union_coordinates {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N) (F : Row b.m → Row b.N → ℝ) :
    centralPairMean f (fun o _ _ => F (orderedPrefix o.1.1 b.K ∪ orderedPrefix o.2.1 b.K)
      (orderedPrefix o.1.2 b.g ∪ orderedPrefix o.2.2 b.g)) =
      𝔼 U ∈ slice b.m (b.K+b.K), 𝔼 V ∈ slice b.N (b.g+b.g), F U V := by
  unfold centralPairMean
  simp only [Last.Lev.realExpect,mul_assoc,← mul_sum,← sum_mul,hf.2.1,one_mul]
  rw [central_pair_aggregate_disintegration hm hI hO (fun U V X Y => F (U∪X) (V∪Y))]
  refine expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
  have hU' := powersetCard_nonempty.mpr (show b.K ≤ U.card by rw [(mem_powersetCard.mp hU).2]; omega)
  have hV' := powersetCard_nonempty.mpr (show b.g ≤ V.card by rw [(mem_powersetCard.mp hV).2]; omega)
  rw [expect_congr rfl (fun X hX => expect_congr rfl (fun Y hY => by
    rw [union_sdiff_of_subset (mem_powersetCard.mp hX).1,union_sdiff_of_subset (mem_powersetCard.mp hY).1])),
    expect_const hV',expect_const hU']

end WindowTree
