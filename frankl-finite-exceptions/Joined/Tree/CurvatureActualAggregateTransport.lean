module

public import Joined.AggregateExtensionMarginal
public import Joined.CentralPairMoments
public import Joined.MergerOverlapAverage
public import Joined.MergerPoolSampling
public import Joined.Tree.CurvatureRankWeightMove

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

private theorem curvature_prefix_positional_membership {n v : ℕ} (hv : v ≤ n) :
    orderInterval (Function.Embedding.refl (Fin n)) 0 v ∈ slice n v := by
  exact mem_powersetCard.mpr ⟨subset_univ _,orderInterval_card _ (by omega)⟩

/-- A nested pair at fixed positions, assigned uniform labels,
has the containing or contained row law at the specified widths. -/
theorem curvature_nested_positions_law {n k l : ℕ} {A B : Row n}
    (hA : A ∈ slice n k) (hB : B ∈ slice n l) (hsub : A ⊆ B ∨ B ⊆ A)
    (F : Row n → Row n → ℝ) :
    (𝔼 p : Equiv.Perm (Fin n), F (p • A) (p • B)) =
      𝔼 X ∈ slice n k, 𝔼 Y ∈ (if k ≤ l then (slice n l).filter (X ⊆ ·) else X.powersetCard l), F X Y := by
  have hAc := (mem_powersetCard.mp hA).2
  have hBc := (mem_powersetCard.mp hB).2
  have hkn : k ≤ n := by
    have H := card_le_univ A
    simpa only [hAc,Fintype.card_fin] using H
  have hInter : (A∩B).card = min k l := by
    rcases hsub with h | h
    · rw [inter_eq_left.mpr h,hAc,min_eq_left (by simpa only [hAc,hBc] using card_le_card h)]
    · rw [inter_eq_right.mpr h,hBc,min_eq_right (by simpa only [hAc,hBc] using card_le_card h)]
  rw [uniform_permuted_occupancy_pair hA hB hInter (fun p => F p.1 p.2),
    merger_overlap_pair_expectation hkn]
  refine expect_congr rfl fun X hX => expect_congr ?_ (fun _ _ => rfl)
  ext Y
  have hXc := (mem_powersetCard.mp hX).2
  by_cases hkl : k ≤ l
  · simp only [hkl,ite_true,min_eq_left hkl,overlapSlice,mem_filter,Window.slice,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨hl,hc⟩
      have he : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by rw [hc,hXc])
      exact ⟨hl,fun y hy => (mem_inter.mp (show y ∈ X ∩ Y by rwa [he])).2⟩
    · rintro ⟨hl,hsub⟩
      exact ⟨hl,by rw [inter_eq_left.mpr hsub,hXc]⟩
  · simp only [hkl,ite_false,min_eq_right (by omega : l ≤ k),overlapSlice,mem_filter,Window.slice,
      mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨hl,hc⟩
      have he : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right (by rw [hc,hl])
      exact ⟨fun y hy => (mem_inter.mp (show y ∈ X ∩ Y by rwa [he])).1,hl⟩
    · rintro ⟨hsub,hl⟩
      exact ⟨hl,by rw [inter_eq_right.mpr hsub,hl]⟩

set_option maxHeartbeats 900000 in
/-- The original central pair and the actual extension at rank z
are precisely the two positional frames under the same full
orders. This identification retains an arbitrary joint weight. -/
theorem curvature_central_extension_order_law {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (hI₀ : b.K+b.K ≤ b.m) (hO₀ : b.g+b.g ≤ b.N) (hSize : b.K+b.g = a.d)
    (z : ℤ) (hi₀ : 0 ≤ 2*(b.K : ℤ)+z) (hi : 2*(b.K : ℤ)+z ≤ b.m)
    (ho₀ : 0 ≤ 2*(b.g : ℤ)-z) (ho : 2*(b.g : ℤ)-z ≤ b.N) (F : Row a.n → Row a.n → ℝ) :
    let A := curvatureAggregatePositions b.m b.N b.K b.g 0
    let B := curvatureAggregatePositions b.m b.N b.K b.g z
    let R (o : ChainOrders b × ChainOrders b) := (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0
    (𝔼 o ∈ centralDisjointOrders b, 𝔼 X ∈ aggregateExtensions b (R o) z, F (R o) X) =
      𝔼 p : ChainOrders b, F (rankPairRow b hm (p.1 • A.1,p.2 • A.2))
        (rankPairRow b hm (p.1 • B.1,p.2 • B.2)) := by
  intro A B R
  let k := (2*(b.K : ℤ)+z).toNat
  let l := (2*(b.g : ℤ)-z).toNat
  have hk : (k : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg hi₀
  have hl : (l : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg ho₀
  have hkl : k+l = a.d+a.d := by omega
  have hA₁ : A.1 ∈ slice b.m (b.K+b.K) := by
    simpa only [A,curvatureAggregatePositions,Int.add_zero,two_mul,← Nat.cast_add,Int.toNat_natCast] using
      (curvature_prefix_positional_membership (n := b.m) hI₀)
  have hA₂ : A.2 ∈ slice b.N (b.g+b.g) := by
    simpa only [A,curvatureAggregatePositions,Int.sub_zero,two_mul,← Nat.cast_add,Int.toNat_natCast] using
      (curvature_prefix_positional_membership (n := b.N) hO₀)
  have hB₁ : B.1 ∈ slice b.m k := curvature_prefix_positional_membership (by omega)
  have hB₂ : B.2 ∈ slice b.N l := curvature_prefix_positional_membership (by omega)
  have hSub (n k l : ℕ) (h : k ≤ l) :
      orderInterval (Function.Embedding.refl (Fin n)) 0 k ⊆
        orderInterval (Function.Embedding.refl (Fin n)) 0 l := by
    intro x hx
    simp only [orderInterval,map_refl,mem_filter,mem_univ,true_and,zero_le,zero_add] at hx ⊢
    exact hx.trans_le h
  have hAB₁ : A.1 ⊆ B.1 ∨ B.1 ⊆ A.1 := by
    rcases le_total (2*(b.K : ℤ)+0).toNat k with h | h
    · exact Or.inl (hSub _ _ _ h)
    · exact Or.inr (hSub _ _ _ h)
  have hAB₂ : A.2 ⊆ B.2 ∨ B.2 ⊆ A.2 := by
    rcases le_total (2*(b.g : ℤ)-0).toNat l with h | h
    · exact Or.inl (hSub _ _ _ h)
    · exact Or.inr (hSub _ _ _ h)
  have hRow (o : ChainOrders b) : (chainOfOrders o).row 0 =
      rankPairRow b hm (orderedPrefix o.1 b.K,orderedPrefix o.2 b.g) := by
    rw [chain_row_prefix hm]
    simp only [Int.add_zero,Int.sub_zero,Int.toNat_natCast,rank_pair_inside_eq,rank_pair_outside_eq,
      rankPairRow]
  have hUnion (U X : Row b.m) (V Y : Row b.N) :
      rankPairRow b hm (U,V) ∪ rankPairRow b hm (X,Y) = rankPairRow b hm (U∪X,V∪Y) := by
    simp only [rankPairRow,map_union]
    ac_rfl
  let G (U : Row b.m) (V : Row b.N) :=
    𝔼 X ∈ aggregateExtensions b (rankPairRow b hm (U,V)) z, F (rankPairRow b hm (U,V)) X
  have hCenter :
      (𝔼 o ∈ centralDisjointOrders b, 𝔼 X ∈ aggregateExtensions b (R o) z, F (R o) X) =
        𝔼 U ∈ slice b.m (b.K+b.K), 𝔼 V ∈ slice b.N (b.g+b.g), G U V := by
    simp only [R,hRow,hUnion]
    rw [central_pair_aggregate_disintegration hm hI₀ hO₀ (fun U V X Y => G (U∪X) (V∪Y))]
    refine expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
    have hUn := powersetCard_nonempty.mpr (show b.K ≤ U.card by rw [(mem_powersetCard.mp hU).2]; omega)
    have hVn := powersetCard_nonempty.mpr (show b.g ≤ V.card by rw [(mem_powersetCard.mp hV).2]; omega)
    rw [expect_congr rfl (fun X hX => expect_congr rfl (fun Y hY => by
      rw [union_sdiff_of_subset (mem_powersetCard.mp hX).1,union_sdiff_of_subset (mem_powersetCard.mp hY).1])),
      expect_const hVn,expect_const hUn]
  let I (U : Row b.m) := if b.K+b.K ≤ k then (slice b.m k).filter (U ⊆ ·) else U.powersetCard k
  let O (V : Row b.N) := if b.g+b.g ≤ l then (slice b.N l).filter (V ⊆ ·) else V.powersetCard l
  let F' (U X : Row b.m) (V Y : Row b.N) :=
    F (rankPairRow b hm (U,V)) (rankPairRow b hm (X,Y))
  have hCoord (U : Row b.m) (hU : U ∈ slice b.m (b.K+b.K))
      (V : Row b.N) (hV : V ∈ slice b.N (b.g+b.g)) :
      G U V = 𝔼 X ∈ I U, 𝔼 Y ∈ O V, F' U X V Y := by
    unfold G
    rw [aggregate_extension_rank_coordinates b hm k l z hkl hk]
    have hUs := (mem_powersetCard.mp hU).2
    have hVs := (mem_powersetCard.mp hV).2
    by_cases hz : 0 ≤ z
    · have hKI : b.K+b.K ≤ k := by omega
      simp only [I,O,hz,hKI,ite_true,F']
      by_cases hz' : z = 0
      · have hl₀ : l = b.g+b.g := by omega
        have he : (slice b.N l).filter (V ⊆ ·) = V.powersetCard l := by
          ext Y
          simp only [Window.slice,mem_filter,mem_powersetCard,subset_univ,true_and]
          constructor
          · rintro ⟨h₁,h₂⟩
            exact ⟨(eq_of_subset_of_card_le h₂ (by omega : Y.card ≤ V.card)).ge,h₁⟩
          · rintro ⟨h₁,h₂⟩
            exact ⟨h₂,(eq_of_subset_of_card_le h₁ (by omega : V.card ≤ Y.card)).ge⟩
        have hKO : b.g+b.g ≤ l := by omega
        rw [if_pos hKO,he]
      · have he : ¬ b.g+b.g ≤ l := by omega
        simp only [he,ite_false]
    · have hKI : ¬ b.K+b.K ≤ k := by omega
      have hKO : b.g+b.g ≤ l := by omega
      simp only [I,O,hz,hKI,hKO,ite_true,ite_false,F']
  rw [hCenter,expect_congr rfl (fun U hU => expect_congr rfl (hCoord U hU))]
  dsimp only [ChainOrders]
  rw [← univ_product_univ,expect_product]
  have hOuter (p : Equiv.Perm (Fin b.m)) :
      (𝔼 q : Equiv.Perm (Fin b.N), F' (p • A.1) (p • B.1) (q • A.2) (q • B.2)) =
      𝔼 V ∈ slice b.N (b.g+b.g), 𝔼 Y ∈ O V, F' (p • A.1) (p • B.1) V Y :=
    curvature_nested_positions_law hA₂ hB₂ hAB₂ (fun V Y => F' (p • A.1) (p • B.1) V Y)
  change _ = 𝔼 p : Equiv.Perm (Fin b.m),
    𝔼 q : Equiv.Perm (Fin b.N), F' (p • A.1) (p • B.1) (q • A.2) (q • B.2)
  rw [expect_congr rfl (fun p _ => hOuter p),
    curvature_nested_positions_law hA₁ hB₁ hAB₁
      (fun U X => 𝔼 V ∈ slice b.N (b.g+b.g), 𝔼 Y ∈ O V, F' U X V Y)]
  exact expect_congr rfl (fun U _ => expect_comm _ _ _)

end WindowTree
