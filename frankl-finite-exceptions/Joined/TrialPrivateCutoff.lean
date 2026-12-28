module

public import Joined.TrialOrderLaw
public import Joined.TrialPrivateNested
public import Joined.TrialPrivateSizes

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def TrialRankTest {α β : Type*} (l h : ℤ) (A : Finset α) (B : Finset β)
    (f : ℤ → Finset α → Finset β → Bool) : Prop :=
  (∀ (X : Finset α) (U : Finset β), (X.card : ℤ) = A.card + l →
    (U.card : ℤ) = B.card - l → f l X U = true) ∧
  (∀ i ∈ Icc l h, ∀ j ∈ Icc l h, i ≤ j →
    ∀ (X Y : Finset α) (U V : Finset β), X ⊆ Y → V ⊆ U →
      (X.card : ℤ) = A.card + i → (Y.card : ℤ) = A.card + j →
      (U.card : ℤ) = B.card - i → (V.card : ℤ) = B.card - j →
      f j Y V = true → f i X U = true)

theorem trial_private_cutoff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (l h : ℤ) (hlh : l ≤ h)
    (A : Finset α) (B : Finset β) (f : ℤ → Finset α → Finset β → Bool)
    (hfit : ∀ i ∈ Icc l h, TrialFits A B i) (hf : TrialRankTest l h A B f)
    (π : Equiv.Perm α) (τ : Equiv.Perm β) (o : TrialRowOrders A B) :
    let R := trialRowAt A B π τ o
    ∃ t ∈ Icc l h, ∀ i ∈ Icc l h, f i (R i).1 (R i).2 = true ↔ i ≤ t := by
  intro R
  have hs (i) (hi : i ∈ Icc l h) := trial_private_row_sizes A B π τ o i (hfit i hi)
  refine trial_nested_order_cutoff l h hlh (fun i => f i (R i).1 (R i).2) ?_ ?_
  · have he := hs l (mem_Icc.mpr ⟨le_rfl,hlh⟩)
    exact hf.1 _ _ he.1 he.2
  · intro i hi j hj hij
    obtain ⟨hX,hY⟩ := trial_private_row_nested A B π τ o i j hij
    exact hf.2 i hi j hj hij _ _ _ _ hX hY (hs i hi).1 (hs j hj).1 (hs i hi).2 (hs j hj).2

end Window.Pairs
