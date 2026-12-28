module

public import Joined.HiddenFieldCubicInheritance
public import Joined.RoundingFieldBoxGeometry

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

set_option maxHeartbeats 650000 in
/-- The cubic moment of the centered sum at the central observation
is bounded by the sum of the hidden cubic norms. -/
theorem rounding_field_central_cubic {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    {J : Type*} [Fintype J] (F : J → HiddenField a)
    (hK : b.K ≤ b.m) (hg : b.g ≤ b.N)
    (hI : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (b.K ≤ (F j).insideSize) (b.K+(F j).insideSize ≤ b.m) (F j).mode)
    (hO : ∀ j, HiddenFieldMode.rec (motive := fun _ => Prop)
      (b.g ≤ (F j).outsideSize) (b.g+(F j).outsideSize ≤ b.N) (F j).mode)
    (hObs : ∀ j U, U ∈ slice b.m b.K → ∀ V ∈ slice b.N b.g,
      ((F j).conditionalRows b (rankPairRow b hm (U,V))).Nonempty) :
    let A (o : ChainOrders b) := ∑ j, ((F j).value b ((chainOfOrders o).row 0)-(F j).center)
    (𝔼 o : ChainOrders b, |A o|^3)^(1/3 : ℝ) ≤
      ∑ j, (𝔼 X ∈ (F j).rows b, |(F j).test X-(F j).center|^3)^(1/3 : ℝ) := by
  classical
  intro A
  let G (j : J) (o : ChainOrders b) := (F j).value b ((chainOfOrders o).row 0)-(F j).center
  have hOne (j : J) : (𝔼 o : ChainOrders b, |G j o|^3)^(1/3 : ℝ) ≤
      (𝔼 X ∈ (F j).rows b, |(F j).test X-(F j).center|^3)^(1/3 : ℝ) := by
    apply Real.rpow_le_rpow (expect_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _) _ (by norm_num)
    simp only [G,chain_row_as_rank_pair hm,Int.add_zero,Int.sub_zero,Int.toNat_natCast]
    rw [← univ_product_univ,expect_product]
    exact hidden_field_cubic_inheritance b hm (F j) b.K b.g hK hg (hI j) (hO j) (hObs j)
  exact (finite_cubic_norm_sum (univ : Finset (ChainOrders b)) (univ : Finset J) G).trans
    (sum_le_sum fun j _ => hOne j)

end WindowRanks
