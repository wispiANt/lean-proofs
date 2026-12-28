module

public import Joined.Tree.RepartitionFreshTransition

@[expose] public section

open Finset Last.Lev WindowSlices
open scoped BigOperators

namespace WindowTree

/-- The two-part spectral reference is the actual iterate of the
one-step product, since the averages in the two parts commute. -/
theorem repartition_product_power_iterate {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (k l a : ℕ) (f : Finset α → Finset β → ℝ) :
    ((repartitionProductPower I J k l 1)^[a]) f = repartitionProductPower I J k l a f := by
  let L (f : Finset α → Finset β → ℝ) (X : Finset α) (Y : Finset β) :=
    repartitionStep I k (fun X' => f X' Y) X
  let R (f : Finset α → Finset β → ℝ) (X : Finset α) (Y : Finset β) :=
    repartitionStep J l (f X) Y
  have hL (a : ℕ) (f : Finset α → Finset β → ℝ) (X : Finset α) (Y : Finset β) :
      (L^[a]) f X Y = ((repartitionStep I k)^[a] (fun X' => f X' Y)) X := by
    induction a generalizing f X Y with
    | zero => rfl
    | succ a ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change repartitionStep I k (fun X' => (L^[a]) f X' Y) X =
        repartitionStep I k (((repartitionStep I k)^[a]) (fun X' => f X' Y)) X
      exact congrArg (fun F => repartitionStep I k F X) (funext fun X' => ih f X' Y)
  have hR (a : ℕ) (f : Finset α → Finset β → ℝ) (X : Finset α) (Y : Finset β) :
      (R^[a]) f X Y = ((repartitionStep J l)^[a] (f X)) Y := by
    induction a generalizing f X Y with
    | zero => rfl
    | succ a ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change repartitionStep J l ((R^[a]) f X) Y =
        repartitionStep J l (((repartitionStep J l)^[a]) (f X)) Y
      exact congrArg (fun F => repartitionStep J l F Y) (funext fun Y' => ih f X Y')
  have hComm : Function.Commute L R := by
    intro F
    funext X Y
    dsimp only [L,R,repartitionStep,inclusionAdjoint,inclusionMean]
    calc
      _ = 𝔼 U ∈ (I.powersetCard (2*k)).filter (fun U => X ⊆ U),
          𝔼 V ∈ (J.powersetCard (2*l)).filter (fun V => Y ⊆ V),
          𝔼 X' ∈ U.powersetCard k, 𝔼 Y' ∈ V.powersetCard l, F X' Y' :=
        expect_congr rfl fun U _ => expect_comm ..
      _ = 𝔼 V ∈ (J.powersetCard (2*l)).filter (fun V => Y ⊆ V),
          𝔼 U ∈ (I.powersetCard (2*k)).filter (fun U => X ⊆ U),
          𝔼 Y' ∈ V.powersetCard l, 𝔼 X' ∈ U.powersetCard k, F X' Y' := by
        rw [expect_comm]
        exact expect_congr rfl fun V _ => expect_congr rfl fun U _ => expect_comm ..
      _ = _ := expect_congr rfl fun V _ => expect_comm ..
  change ((L ∘ R)^[a]) f = _
  rw [hComm.comp_iterate]
  funext X Y
  change (L^[a]) ((R^[a]) f) X Y = _
  rw [hL]
  simp only [hR,repartitionProductPower]

/-- The spectral reference sends bounded tests on the two central
slices to bounded tests on the same slices. -/
theorem repartition_product_power_bounded {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (k l a : ℕ) (f : Finset α → Finset β → ℝ)
    (hI : 2*k ≤ I.card) (hJ : 2*l ≤ J.card)
    (hf : ∀ X ∈ I.powersetCard k, ∀ Y ∈ J.powersetCard l, |f X Y| ≤ 1)
    (X : Finset α) (hX : X ∈ I.powersetCard k) (Y : Finset β) (hY : Y ∈ J.powersetCard l) :
    |repartitionProductPower I J k l a f X Y| ≤ 1 := by
  rw [← repartition_product_power_iterate]
  induction a generalizing X Y with
  | zero => exact hf X hX Y hY
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    rw [← fresh_product_repartition_transition I X J Y k l hX hY]
    have hx := mem_powersetCard.mp hX
    have hy := mem_powersetCard.mp hY
    have hn (P : Finset α) (hP : P ∈ (I \ X).powersetCard k) :
        ((X∪P).powersetCard k).Nonempty := ⟨X,mem_powersetCard.mpr ⟨subset_union_left,hx.2⟩⟩
    have hm (Q : Finset β) (hQ : Q ∈ (J \ Y).powersetCard l) :
        ((Y∪Q).powersetCard l).Nonempty := ⟨Y,mem_powersetCard.mpr ⟨subset_union_left,hy.2⟩⟩
    have hg (P : Finset α) (hP : P ∈ (I \ X).powersetCard k)
        (Q : Finset β) (hQ : Q ∈ (J \ Y).powersetCard l) :
        |𝔼 U ∈ (X∪P).powersetCard k, 𝔼 V ∈ (Y∪Q).powersetCard l,
            ((repartitionProductPower I J k l 1)^[a]) f U V| ≤ 1 := by
      have hi : X∪P ⊆ I := union_subset hx.1 ((mem_powersetCard.mp hP).1.trans sdiff_subset)
      have hj : Y∪Q ⊆ J := union_subset hy.1 ((mem_powersetCard.mp hQ).1.trans sdiff_subset)
      apply abs_le.mpr
      constructor
      · rw [← expect_const (hn P hP) (-1 : ℝ)]
        refine expect_le_expect fun U hU => ?_
        rw [← expect_const (hm Q hQ) (-1 : ℝ)]
        exact expect_le_expect fun V hV => (abs_le.mp (ih U (powersetCard_mono hi hU)
          V (powersetCard_mono hj hV))).1
      · rw [← expect_const (hn P hP) (1 : ℝ)]
        refine expect_le_expect fun U hU => ?_
        rw [← expect_const (hm Q hQ) (1 : ℝ)]
        exact expect_le_expect fun V hV => (abs_le.mp (ih U (powersetCard_mono hi hU)
          V (powersetCard_mono hj hV))).2
    have hnx : ((I \ X).powersetCard k).Nonempty := powersetCard_nonempty.mpr (by
      rw [card_sdiff_of_subset hx.1,hx.2]; omega)
    have hny : ((J \ Y).powersetCard l).Nonempty := powersetCard_nonempty.mpr (by
      rw [card_sdiff_of_subset hy.1,hy.2]; omega)
    exact abs_le.mpr ⟨by
      rw [← expect_const hnx (-1 : ℝ)]
      refine expect_le_expect fun P hP => ?_
      rw [← expect_const hny (-1 : ℝ)]
      exact expect_le_expect fun Q hQ => (abs_le.mp (hg P hP Q hQ)).1,by
      rw [← expect_const hnx (1 : ℝ)]
      refine expect_le_expect fun P hP => ?_
      rw [← expect_const hny (1 : ℝ)]
      exact expect_le_expect fun Q hQ => (abs_le.mp (hg P hP Q hQ)).2⟩

end WindowTree
