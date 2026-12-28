module

public import Joined.TrialJointOrder
public import Joined.TrialMarkedScore

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace Window.Pairs

private theorem other_marginal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a : ℕ) (B : Finset β) (f : Finset α → Finset β → ℝ) :
    (𝔼 τ : Equiv.Perm β, smean univ a (fun X => f X (B.map τ.toEmbedding))) =
    𝔼 X ∈ powersetCard a (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y := by
  unfold smean
  rw [expect_comm]
  exact expect_congr rfl fun X _ => trial_permutation_slice B (f X)

/-- The shared inside term for the actual order and one product mode. -/
theorem trial_marked_order_score {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (h : Disjoint A C) (p : α) (hp : p ∈ A)
    (hroom : A.card - 1 + 2 * (C.card + 1) ≤ Fintype.card α)
    (f g : Finset α → Finset β → ℝ) (c : α → ℝ) (hc : ∑ x : α, c x = 0)
    (L R T U V : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hbound : ∀ x, |c x| ≤ L)
    (hf : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 2) ≤ R ^ 2)
    (hg : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 2) ≤ T ^ 2)
    (hf4 : (𝔼 X ∈ powersetCard A.card (univ : Finset α),
      𝔼 Y ∈ powersetCard B.card (univ : Finset β), f X Y ^ 4) ≤ U ^ 4)
    (hg4 : (𝔼 X ∈ powersetCard (C.card+1) (univ : Finset α),
      𝔼 Y ∈ powersetCard D.card (univ : Finset β), g X Y ^ 4) ≤ V ^ 4) :
    let n : ℝ := A.card
    |𝔼 π : Equiv.Perm α, 𝔼 τ : Equiv.Perm β,
      f (A.map π.toEmbedding) (B.map τ.toEmbedding) * c (π p) *
        g ((insert p C).map π.toEmbedding) (D.map τ.toEmbedding)| ≤
      R * T * (L * (2 / Real.sqrt (↑(C.card+1 : ℕ)))) +
      U * V * Real.sqrt ((n * (Fintype.card α - n) / (Fintype.card α * (Fintype.card α - 1))) *
        (∑ x : α, c x ^ 2) / n^2) := by
  intro n
  have ha : A.card - 1 + 1 = A.card := Nat.sub_add_cancel (card_pos.mpr ⟨p, hp⟩)
  have hm := trial_marked_score_mode univ (univ : Finset α) (A.card - 1) (C.card+1)
    (by omega) (by rw [card_univ]; exact hroom)
    (fun (τ : Equiv.Perm β) X => f X (B.map τ.toEmbedding))
    (fun τ X => g X (D.map τ.toEmbedding))
    c hc L R T U V hL hR hT hU hV (fun x _ => hbound x)
    (by rw [ha]; exact (other_marginal A.card B (fun X Y => f X Y ^ 2)).trans_le hf)
    ((other_marginal (C.card+1) D (fun X Y => g X Y ^ 2)).trans_le hg)
    (by rw [ha]; exact (other_marginal A.card B (fun X Y => f X Y ^ 4)).trans_le hf4)
    ((other_marginal (C.card+1) D (fun X Y => g X Y ^ 4)).trans_le hg4)
  simp only [ha, card_univ, Nat.add_sub_cancel] at hm
  refine le_trans (le_of_eq ?_) hm
  congr 1
  rw [expect_comm]
  refine expect_congr rfl fun τ _ => ?_
  rw [trial_marked_order A C h p hp (fun X Y x =>
    f X (B.map τ.toEmbedding) * c x * g Y (D.map τ.toEmbedding))]
  simp only [smean, mul_expect]

end Window.Pairs
