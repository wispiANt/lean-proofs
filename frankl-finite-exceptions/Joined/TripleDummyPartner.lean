module

public import Joined.TripleObservedAxis

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_dummy_partner {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a b k m : ℕ)
    (ha : a+b ≤ Fintype.card α) (hk : k+m ≤ Fintype.card β)
    (f w : Finset α → Finset β → ℝ) :
    trialSized a b k m f (fun _ _ => 1) (fun X _ U _ => w X U) =
      𝔼 X ∈ (univ : Finset α).powersetCard a, 𝔼 U ∈ (univ : Finset β).powersetCard k,
        f X U * w X U := by
  unfold trialSized LastTools.smean
  apply expect_congr rfl
  intro X hX
  have hy : ((univ \ X).powersetCard b).Nonempty := by
    rw [powersetCard_nonempty,card_sdiff_of_subset (subset_univ _),card_univ,
      (mem_powersetCard.mp hX).2]
    omega
  rw [expect_const hy]
  apply expect_congr rfl
  intro U hU
  have hv : ((univ \ U).powersetCard m).Nonempty := by
    rw [powersetCard_nonempty,card_sdiff_of_subset (subset_univ _),card_univ,
      (mem_powersetCard.mp hU).2]
    omega
  rw [expect_const hv,mul_one]

end Window.Pairs
