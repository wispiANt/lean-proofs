module

public import Joined.CentralPairConditionalFirst
public import Joined.CentralResidualMoments
public import Joined.HiddenFieldCoordinates
public import Joined.Tree.CurvaturePartnerDrift

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- In the central disjoint experiment, a test of the second row
can be replaced by its avoiding-field value while keeping the full
first order, including its private resize to the tested rank. -/
theorem curvature_central_partner_phase_law {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (hI : b.K+b.K ≤ b.m) (hO : b.g+b.g ≤ b.N)
    (G : ChainOrders b → ℝ) (q : Row a.n → ℝ) :
    let H : HiddenField a := ⟨.avoids,b.K,b.g,q,0⟩
    (𝔼 o ∈ centralDisjointOrders b, G o.1*q ((chainOfOrders o.2).row 0)) =
      𝔼 o : ChainOrders b, G o*H.value b ((chainOfOrders o).row 0) := by
  intro H
  have hRow (U : Row b.m) (V : Row b.N) (o : ChainOrders b) (ho : o ∈ centralOrderFiber b U V) :
      (chainOfOrders o).row 0 = rankPairRow b hm (U,V) := by
    have h := (mem_filter.mp ho).2
    simp only [chain_row_as_rank_pair hm,Int.add_zero,Int.sub_zero,Int.toNat_natCast,h.1,h.2]
  have hHidden {n k : ℕ} (X : Row n) :
      hiddenPartRows .avoids k X = Xᶜ.powersetCard k := by
    ext Y
    simp only [hiddenPartRows,HiddenFieldMode.rec,mem_filter,Window.slice,mem_powersetCard,subset_univ,true_and]
    rw [and_comm,disjoint_comm,← subset_compl_iff_disjoint_right]
  rw [central_pair_conditioned_first hm hI hO (fun p r => G p*q ((chainOfOrders r).row 0)),
    central_row_conditioned_mean (by omega) (by omega)]
  refine expect_congr rfl fun U hU => expect_congr rfl fun V hV => ?_
  let S := centralOrderFiber b U V
  have hRHS :
      (𝔼 p ∈ S, G p*H.value b ((chainOfOrders p).row 0)) =
        𝔼 p ∈ S, G p*(𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g, q (rankPairRow b hm (X,Y))) := by
    refine expect_congr rfl fun p hp => ?_
    rw [hRow U V p hp,hidden_field_value_coordinates b hm H (U,V)]
    simp only [H,hHidden]
  change _ = 𝔼 o ∈ S, G o*H.value b ((chainOfOrders o).row 0)
  rw [hRHS]
  have hL (X : Row b.m) (hX : X ∈ Uᶜ.powersetCard b.K)
      (Y : Row b.N) (hY : Y ∈ Vᶜ.powersetCard b.g) :
      (𝔼 p ∈ S, 𝔼 r ∈ centralOrderFiber b X Y, G p*q ((chainOfOrders r).row 0)) =
        𝔼 p ∈ S, G p*q (rankPairRow b hm (X,Y)) := by
    have hX' : X ∈ slice b.m b.K := mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hX).2⟩
    have hY' : Y ∈ slice b.N b.g := mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hY).2⟩
    exact expect_congr rfl fun p _ =>
      (expect_congr rfl fun r hr => by rw [hRow X Y r hr]).trans
        (expect_const (central_order_fiber_nonempty (by omega) (by omega) X Y hX' hY') _)
  rw [expect_congr rfl (fun X hX => expect_congr rfl (hL X hX))]
  rw [expect_congr rfl (fun X _ => expect_comm (Vᶜ.powersetCard b.g) S
    (fun Y p => G p*q (rankPairRow b hm (X,Y))))]
  simp only [mul_expect]
  rw [expect_comm (Uᶜ.powersetCard b.K) S
    (fun X p => 𝔼 Y ∈ Vᶜ.powersetCard b.g, G p*q (rankPairRow b hm (X,Y)))]

end WindowTree
