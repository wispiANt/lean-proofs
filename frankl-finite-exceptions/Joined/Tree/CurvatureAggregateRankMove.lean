module

public import Joined.Tree.CurvatureActualAggregateDrift
public import Joined.Tree.PositionIntervals

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The positional aggregate at a fixed pair rank. -/
def curvatureAggregatePositions (m N K g : ℕ) (z : ℤ) : Row m × Row N :=
  (orderInterval (Function.Embedding.refl (Fin m)) 0 (2*(K : ℤ)+z).toNat,
   orderInterval (Function.Embedding.refl (Fin N)) 0 (2*(g : ℤ)-z).toNat)

private theorem curvature_prefix_subset {m k l : ℕ} (h : k ≤ l) :
    orderInterval (Function.Embedding.refl (Fin m)) 0 k ⊆
      orderInterval (Function.Embedding.refl (Fin m)) 0 l := by
  intro x hx
  simp only [orderInterval,map_refl,mem_filter,mem_univ,true_and,zero_le,zero_add] at hx ⊢
  omega

/-- At two feasible aggregate ranks, the actual positional order
couples the inside addition and outside deletion by precisely the
difference of their offsets. -/
theorem curvature_aggregate_rank_move_geometry {m N K g : ℕ} (z z' : ℤ) (hz : z ≤ z')
    (h₁ : 0 ≤ 2*(K : ℤ)+z) (h₂ : 0 ≤ 2*(g : ℤ)-z')
    (h₃ : 2*(K : ℤ)+z' ≤ m) (h₄ : 2*(g : ℤ)-z ≤ N) :
    let A := curvatureAggregatePositions m N K g z
    let B := curvatureAggregatePositions m N K g z'
    A.1 ∈ slice m (2*(K : ℤ)+z).toNat ∧ A.2 ∈ slice N (2*(g : ℤ)-z).toNat ∧
      A.1 ⊆ B.1 ∧ B.2 ⊆ A.2 ∧
      (B.1 \ A.1).card = (z'-z).toNat ∧ (A.2 \ B.2).card = (z'-z).toNat := by
  intro A B
  have ha : A.1.card = (2*(K : ℤ)+z).toNat := orderInterval_card _ (by omega)
  have hb : B.1.card = (2*(K : ℤ)+z').toNat := orderInterval_card _ (by omega)
  have hc : A.2.card = (2*(g : ℤ)-z).toNat := orderInterval_card _ (by omega)
  have hd : B.2.card = (2*(g : ℤ)-z').toNat := orderInterval_card _ (by omega)
  have hai : A.1 ⊆ B.1 := curvature_prefix_subset (by omega)
  have hao : B.2 ⊆ A.2 := curvature_prefix_subset (by omega)
  exact ⟨mem_powersetCard.mpr ⟨subset_univ _,ha⟩,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
    hai,hao,by rw [card_sdiff_of_subset hai,hb,ha]; omega,
    by rw [card_sdiff_of_subset hao,hc,hd]; omega⟩

end WindowTree
