module

public import Joined.TrialDisjointProduct
public import Joined.TrialRowOrderLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

abbrev TrialPairOrders {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β) :=
  Equiv.Perm α × Equiv.Perm β × TrialRowOrders A B × TrialRowOrders C D

theorem trial_pair_endpoint {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (i j : ℤ) (hi : TrialFits A B i) (hj : TrialFits C D j)
    (f g : Finset α → Finset β → ℝ) (W : Finset α → Finset α → Finset β → Finset β → ℝ) :
    let R (o : TrialPairOrders A C B D) := trialRowAt A B o.1 o.2.1 o.2.2.1 i
    let T (o : TrialPairOrders A C B D) := trialRowAt C D o.1 o.2.1 o.2.2.2 j
    (𝔼 o : TrialPairOrders A C B D,
      f (R o).1 (R o).2 * g (T o).1 (T o).2 *
        W (A.map o.1.toEmbedding) (C.map o.1.toEmbedding)
          (B.map o.2.1.toEmbedding) (D.map o.2.1.toEmbedding)) =
    𝔼 X ∈ powersetCard A.card (univ : Finset α), 𝔼 Y ∈ powersetCard C.card (univ \ X),
      𝔼 U ∈ powersetCard B.card (univ : Finset β), 𝔼 V ∈ powersetCard D.card (univ \ U),
        trialContinue i f X U * trialContinue j g Y V * W X Y U V := by
  intro R T
  rw [← trial_disjoint_product_order A C B D hac hbd
    (fun X Y U V => trialContinue i f X U * trialContinue j g Y V * W X Y U V)]
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun π _ => ?_
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun τ _ => ?_
  rw [← univ_product_univ,expect_product,← trial_row_order_law A B π τ i hi f,
    ← trial_row_order_law C D π τ j hj g]
  simp only [R,T,← expect_mul,← mul_expect]

end Window.Pairs
