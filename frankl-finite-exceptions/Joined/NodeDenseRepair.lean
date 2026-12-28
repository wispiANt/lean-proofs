module

public import Joined.StripTreePoolNatTransport

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_dense_repair (q : ℕ) (hq : 2 ≤ q) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {m n k l b : ℕ}, 0 < k → 0 < l → 8 ≤ b →
      ∀ (A : Finset (RowPair m n)) (U : RowPair m n), U ∈ productSlice m n (b*k) (b*l) →
      PartIncreasing k l (fun X => -(if X ∉ A then (1:ℝ) else 0)) →
      density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∉ A) ≤ κ →
      singleRepairable b k l (b/q) A U := by
  obtain ⟨κ,hκ,hrepair⟩ := nat_small_density_repairOne q hq
  refine ⟨κ,hκ,?_⟩
  intro m n k l b hk hl hb A U hU hshift hmiss
  obtain ⟨hU1,hU2⟩ := mem_product.mp hU
  let F := natRejection k l A
  have hF (X Y : Finset ℕ) : F X Y = 0 ∨ F X Y = 1 := by
    unfold F natRejection
    split <;> simp
  apply poolRepairable_of_natRepairOne
  refine hrepair k l hk hl F hF hb ?_ ?_ (natRejection_increasing A U hshift) ?_
  · simpa [liftNat] using (mem_powersetCard.mp hU1).2
  · simpa [liftNat] using (mem_powersetCard.mp hU2).2
  · exact (natRejection_density A U).trans_le hmiss

end Window.Pairs
