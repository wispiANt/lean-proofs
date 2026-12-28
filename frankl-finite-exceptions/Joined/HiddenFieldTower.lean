module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- The containing-field average at a smaller observation is the
mean of its terminal values over all enlargements of a specified size. -/
theorem containing_field_tower_finite {α : Type*} [DecidableEq α] (P : Finset α)
    (b c : ℕ) (hbc : b ≤ c) (f : Finset α → ℝ) :
    (𝔼 U ∈ P.powersetCard b, 𝔼 A ∈ (P.powersetCard c).filter (U ⊆ ·), f A) =
      𝔼 A ∈ P.powersetCard c, f A := by
  have hA (U : Finset α) (hU : U ∈ P.powersetCard b) :
      ((P.powersetCard c).filter (U ⊆ ·)).card = (P.card-b).choose (c-b) := by
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hU
    simpa only [hCard] using card_filter_powersetCard_subset U P c hSub (hCard.trans_le hbc)
  have hF (A : Finset α) (hA : A ∈ P.powersetCard c) :
      (P.powersetCard b).filter (· ⊆ A) = A.powersetCard b := by
    have hAP := (mem_powersetCard.mp hA).1
    ext U
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hAP,h.2⟩,h.1⟩⟩
  have hB (A : Finset α) (hA : A ∈ P.powersetCard c) :
      ((P.powersetCard b).filter (· ⊆ A)).card = c.choose b := by
    rw [hF A hA,card_powersetCard,(mem_powersetCard.mp hA).2]
  rw [WindowTree.expect_regular_incidence (P.powersetCard b) (P.powersetCard c)
    (· ⊆ ·) hA hB (fun _ A => f A)]
  apply expect_congr rfl
  intro A hA
  rw [hF A hA]
  exact expect_const (powersetCard_nonempty.mpr (hbc.trans_eq (mem_powersetCard.mp hA).2.symm)) _

/-- The same conditional-mean relation for an avoiding field holds
whenever the new observation and hidden set fit in the available labels. -/
theorem avoiding_field_tower_finite {α : Type*} [DecidableEq α] (P : Finset α)
    (b c : ℕ) (hbc : b+c ≤ P.card) (f : Finset α → ℝ) :
    (𝔼 U ∈ P.powersetCard b, 𝔼 A ∈ (P.powersetCard c).filter (Disjoint U), f A) =
      𝔼 A ∈ P.powersetCard c, f A := by
  have hRow (U : Finset α) (d : ℕ) :
      (P.powersetCard d).filter (Disjoint U) = (P \ U).powersetCard d := by
    ext A
    simp only [mem_filter,mem_powersetCard,subset_sdiff,disjoint_comm (a := U)]
    tauto
  have hA (U : Finset α) (hU : U ∈ P.powersetCard b) :
      ((P.powersetCard c).filter (Disjoint U)).card = (P.card-b).choose c := by
    rw [hRow,card_powersetCard,card_sdiff_of_subset (mem_powersetCard.mp hU).1,
      (mem_powersetCard.mp hU).2]
  have hCol (A : Finset α) :
      (P.powersetCard b).filter (fun U => Disjoint U A) = (P \ A).powersetCard b := by
    rw [← hRow A b]
    ext U
    simp only [mem_filter,disjoint_comm (a := U)]
  have hB (A : Finset α) (hA : A ∈ P.powersetCard c) :
      ((P.powersetCard b).filter (fun U => Disjoint U A)).card = (P.card-c).choose b := by
    rw [hCol,card_powersetCard,card_sdiff_of_subset (mem_powersetCard.mp hA).1,
      (mem_powersetCard.mp hA).2]
  rw [WindowTree.expect_regular_incidence (P.powersetCard b) (P.powersetCard c)
    Disjoint hA hB (fun _ A => f A)]
  apply expect_congr rfl
  intro A hA
  rw [hCol]
  apply expect_const
  rw [powersetCard_nonempty,card_sdiff_of_subset (mem_powersetCard.mp hA).1,
    (mem_powersetCard.mp hA).2]
  omega

end WindowRanks
