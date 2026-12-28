module

public import Joined.TrialPrivatePathNorm

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs

/-- Both parts of a signed test can be privately continued,
retaining the terminal support probability for either moment. -/
theorem trial_product_path_mask_norm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (N : Finset β) (s t : List Bool)
    (a b c d : ℕ) (f : Finset α → Finset β → ℝ) (event : Finset α → Finset β → Bool)
    (hs : ∃ sizes : ℕ → ℕ, sizes 0 = a ∧ sizes s.length = b ∧
      ∀ j (hj : j < s.length), sizes j ≤ M.card ∧ sizes (j+1) ≤ M.card ∧
        (if s[j] then sizes (j+1) = sizes j + 1 else sizes j = sizes (j+1) + 1))
    (ht : ∃ sizes : ℕ → ℕ, sizes 0 = c ∧ sizes t.length = d ∧
      ∀ j (hj : j < t.length), sizes j ≤ N.card ∧ sizes (j+1) ≤ N.card ∧
        (if t[j] then sizes (j+1) = sizes j + 1 else sizes j = sizes (j+1) + 1))
    (hf : ∀ X ∈ powersetCard b M, ∀ Y ∈ powersetCard d N,
      |f X Y| ≤ if event X Y then (1 : ℝ) else 0)
    (m : ℕ) (hm : m = 2 ∨ m = 4) :
    (𝔼 X ∈ powersetCard a M, 𝔼 Y ∈ powersetCard c N,
      trialPrivateRowTest M s (fun U => trialPrivateRowTest N t (f U) Y) X ^ m) ≤
      𝔼 U ∈ powersetCard b M, 𝔼 V ∈ powersetCard d N,
        if event U V then (1 : ℝ) else 0 := by
  rw [expect_comm]
  calc
    _ ≤ 𝔼 Y ∈ powersetCard c N, 𝔼 U ∈ powersetCard b M,
        trialPrivateRowTest N t (f U) Y ^ m := by
      refine expect_le_expect fun Y _ => ?_
      let g (U : Finset α) := trialPrivateRowTest N t (f U) Y
      rw [← trial_private_row_path_marginal M s a b (fun U => g U ^ m) hs]
      exact expect_le_expect fun X _ => trial_private_path_power M s g X m hm
    _ ≤ _ := by
      rw [expect_comm]
      exact expect_le_expect fun U hU =>
        trial_private_path_mask_norm N t c d (f U) (event U) ht (hf U hU) m hm

end Window.Pairs
