module

public import Joined.HiddenPartTower
public import Joined.ResizeRankContraction

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- One further containing draw from a uniform containing draw
preserves uniform containment at the new rank. -/
theorem containing_grow_uniform_exact {n k l : ℕ} (X : Row n)
    (hk : X.card ≤ k) (hkl : k ≤ l) (F : Row n → ℝ) :
    (𝔼 Y ∈ (slice n k).filter (X ⊆ ·),
      𝔼 Z ∈ (slice n l).filter (Y ⊆ ·), F Z) =
      𝔼 Z ∈ (slice n l).filter (X ⊆ ·), F Z := by
  have h (U : Row n) : (slice n l).filter (U ⊆ ·) = hiddenPartRows .contains l U := by
    ext A
    simp only [hiddenPartRows,mem_filter]
  simp only [h]
  exact hidden_part_containing_tower X rfl hk hkl F

/-- Shrinking a uniform subset in a fixed population preserves the
uniform law in that population at the final rank. -/
theorem shrinking_population_tower {n k l : ℕ} (P : Row n)
    (hkl : l ≤ k) (hk : k ≤ P.card) (F : Row n → ℝ) :
    (𝔼 A ∈ P.powersetCard k, 𝔼 B ∈ A.powersetCard l, F B) =
      𝔼 B ∈ P.powersetCard l, F B := by
  have hSet (A : Row n) (hA : A ∈ P.powersetCard k) :
      A.powersetCard l = (P.powersetCard l).filter (· ⊆ A) := by
    have hAP := (mem_powersetCard.mp hA).1
    ext B
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun ⟨hB,hC⟩ => ⟨⟨hB.trans hAP,hC⟩,hB⟩,fun ⟨hB,hC⟩ => ⟨hC,hB.2⟩⟩
  rw [expect_congr rfl (fun A hA => expect_congr (hSet A hA) (fun _ _ => rfl))]
  have hRow (A : Row n) (hA : A ∈ P.powersetCard k) :
      ((P.powersetCard l).filter (· ⊆ A)).card = k.choose l := by
    rw [← hSet A hA,card_powersetCard,(mem_powersetCard.mp hA).2]
  have hCol (B : Row n) (hB : B ∈ P.powersetCard l) :
      ((P.powersetCard k).filter (B ⊆ ·)).card = (P.card-l).choose (k-l) := by
    obtain ⟨hBP,hBC⟩ := mem_powersetCard.mp hB
    rw [card_filter_powersetCard_subset B P k hBP (hBC.trans_le hkl),hBC]
  rw [WindowTree.expect_regular_incidence (P.powersetCard k) (P.powersetCard l)
    (fun A B => B ⊆ A) hRow hCol (fun _ B => F B)]
  apply expect_congr rfl
  intro B hB
  apply expect_const
  rw [← card_pos,hCol B hB]
  exact Nat.choose_pos (by omega)

end WindowRanks
