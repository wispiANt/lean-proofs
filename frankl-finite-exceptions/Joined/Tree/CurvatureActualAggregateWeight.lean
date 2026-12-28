module

public import Joined.PrivateProjectionEnergy
public import Joined.Tree.CurvatureActualAggregateTransport

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

theorem curvature_score_rank_pair {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (U : Row b.m) (V : Row b.N) :
    score c (rankPairRow b hm (U,V)) =
      (∑ x ∈ U,c (rankPairInside b hm x))+(∑ y ∈ V,c (rankPairOutside b hm y)) := by
  have hD : Disjoint (U.map (rankPairInside b hm)) (V.map (rankPairOutside b hm)) := by
    apply disjoint_compl_right.mono
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      exact orderEmbOfFin_mem _ _ _
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      exact orderEmbOfFin_mem _ _ _
  simp only [score,rankPairRow,Prod.fst,Prod.snd,sum_union hD,sum_map]

set_option maxHeartbeats 800000 in
/-- Rank-by-rank estimate for the change from the central
aggregate's score to the tested aggregate's score. The coefficient
vector can already include normalization by the row scale. -/
theorem curvature_actual_aggregate_weight_move {a : Parameters} {b : Split a} (hm : b.m ≤ a.n)
    (hI₀ : b.K+b.K ≤ b.m) (hO₀ : b.g+b.g ≤ b.N) (hSize : b.K+b.g = a.d)
    (z : ℤ) (hi₀ : 0 ≤ 2*(b.K : ℤ)+z) (hi : 2*(b.K : ℤ)+z ≤ b.m)
    (ho₀ : 0 ≤ 2*(b.g : ℤ)-z) (ho : 2*(b.g : ℤ)-z ≤ b.N)
    (c : Fin a.n → ℝ) (W : Row a.n → ℝ) (h h' : ℝ → ℝ) (L F v s : ℝ)
    (hL : 0 ≤ L) (hF : 0 ≤ F) (hW : ∀ A, |W A| ≤ 1)
    (hLip : ∀ x, |h' x| ≤ L)
    (hTaylor : ∀ x y, |h (x+y)-h x-h' x*y| ≤ F*y^2) :
    let k := (2*(b.K : ℤ)+z).toNat
    let l := (2*(b.g : ℤ)-z).toNat
    let S := slice b.m k ×ˢ slice b.N l
    let I (U : Row b.m) := if z ≤ 0 then Uᶜ else U
    let O (V : Row b.N) := if z ≤ 0 then V else Vᶜ
    let C (x : Fin b.m) := c (rankPairInside b hm x)
    let D (y : Fin b.N) := c (rankPairOutside b hm y)
    let R (o : ChainOrders b × ChainOrders b) := (chainOfOrders o.1).row 0 ∪ (chainOfOrders o.2).row 0
    (𝔼 p ∈ S, ((𝔼 x ∈ I p.1, (C x)^2)+(𝔼 y ∈ O p.2, (D y)^2))) ≤ v →
    (𝔼 p ∈ S, ((𝔼 x ∈ I p.1, C x)^2+(𝔼 y ∈ O p.2, D y)^2)) ≤ s →
    |𝔼 o ∈ centralDisjointOrders b, 𝔼 X ∈ aggregateExtensions b (R o) z,
        W X*(h (score c (R o))-h (score c X))| ≤
      L*(z.natAbs : ℝ)*Real.sqrt (2*s)+2*F*((z.natAbs : ℝ)*v+(z.natAbs : ℝ)^2*s) := by
  intro k l S I O C D R hv hs
  rw [curvature_central_extension_order_law hm hI₀ hO₀ hSize z hi₀ hi ho₀ ho
    (fun A X => W X*(h (score c A)-h (score c X)))]
  simp only [curvature_score_rank_pair]
  exact curvature_aggregate_weight_to_center z hi₀ hi (by omega) ho₀ ho (by omega)
    C D (fun U V => W (rankPairRow b hm (U,V))) h h' L F v s hL hF
    (fun p _ => hW (rankPairRow b hm p)) (fun _ _ => hLip _) (fun _ _ y => hTaylor _ y) hv hs

end WindowTree
