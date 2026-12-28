module

public import Joined.TrialSubslice

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem node_complement_mean {α : Type*} [DecidableEq α]
    (M : Finset α) (b : ℕ) (hb : b ≤ M.card) (F : Finset α → ℝ) :
    smean M b (fun X => F (M \ X)) = smean M (M.card - b) F := by
  apply expect_bij' (fun X _ => M \ X) (fun Y _ => M \ Y)
  · intro X hX
    obtain ⟨hXM, hcard⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hXM, hcard]⟩
  · intro Y hY
    obtain ⟨hYM, hcard⟩ := mem_powersetCard.mp hY
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hYM, hcard]; omega⟩
  · intro X hX
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hX).1
  · intro Y hY
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hY).1
  · intro X _
    rfl
theorem node_pool_reveal {α : Type*} [DecidableEq α] (M : Finset α) (k n : ℕ)
    (hk : k ≤ n) (hn : n ≤ M.card) (f : Finset α → Finset α → ℝ) :
    (𝔼 U ∈ M.powersetCard n, 𝔼 X ∈ U.powersetCard k, f U X) =
      𝔼 X ∈ M.powersetCard k, 𝔼 Y ∈ (M \ X).powersetCard (n-k), f (X ∪ Y) X := by
  have h := node_complement_mean M (M.card-n) (by omega) (fun U => smean U k (f U))
  rw [show M.card-(M.card-n) = n by omega] at h
  change smean M n (fun U => smean U k (f U)) = _
  rw [← h,uniform_disjoint_swap M (M.card-n) k (fun Z X => f (M \ Z) X)]
  refine expect_congr rfl fun X hX => ?_
  obtain ⟨hxm,hx⟩ := mem_powersetCard.mp hX
  have h₁ : (M \ X).card = M.card-k := by rw [card_sdiff_of_subset hxm,hx]
  have hh := node_complement_mean (M \ X) (M.card-n) (by omega) (fun Y => f (X ∪ Y) X)
  rw [show (M \ X).card-(M.card-n) = n-k by omega] at hh
  refine Eq.trans ?_ hh
  refine expect_congr rfl fun Z hZ => ?_
  obtain ⟨hzm,hd⟩ := subset_sdiff.mp (mem_powersetCard.mp hZ).1
  have he : M \ Z = X ∪ ((M \ X) \ Z) := by
    ext i
    simp only [mem_sdiff,mem_union]
    have ht : i ∈ X → i ∉ Z := fun hx => disjoint_left.mp hd.symm hx
    have hs : i ∈ X → i ∈ M := fun hx => hxm hx
    tauto
  exact congrArg (fun U => f U X) he

end Window.Pairs
