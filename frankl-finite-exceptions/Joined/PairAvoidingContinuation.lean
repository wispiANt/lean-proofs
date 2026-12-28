module

public import Joined.PairFrozenReplacementBudget

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The avoiding field with the private test continued by the
deterministic passing probabilities beyond the clip. -/
noncomputable def pairAvoidingContinuedField {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (j : ℤ) : HiddenField a :=
  { pairAvoidingField f j with test := privateRankContinued f j }

private theorem avoiding_part_rows_eq {n d : ℕ} (X : Row n) :
    hiddenPartRows .avoids d X = Xᶜ.powersetCard d := by
  ext Y
  simp only [hiddenPartRows,mem_filter,slice,mem_powersetCard,subset_univ,true_and]
  have H : Disjoint X Y ↔ Y ⊆ Xᶜ := by
    rw [disjoint_left]
    exact ⟨fun h x hx => mem_compl.mpr (fun hX => h hX hx),
      fun h x hx hy => mem_compl.mp (h hy) hx⟩
  rw [H,and_comm]

/-- On a feasible observed row, continuing the test before taking its
avoiding mean agrees with continuing the mean after evaluation. -/
theorem pair_avoiding_continued_field_value {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n) (hL : L ≤ M)
    (j : ℤ) (U : Row b.m) (V : Row b.N)
    (hU : ((b.K : ℤ)+j).toNat ≤ Uᶜ.card) (hV : ((b.g : ℤ)-j).toNat ≤ Vᶜ.card) :
    (pairAvoidingContinuedField f j).value b (rankPairRow b hm (U,V)) =
      pairAvoidingExtended f j (rankPairRow b hm (U,V)) := by
  classical
  rw [pairAvoidingExtended]
  have hUI : (Uᶜ.powersetCard ((b.K : ℤ)+j).toNat).Nonempty := powersetCard_nonempty.mpr hU
  have hVI : (Vᶜ.powersetCard ((b.g : ℤ)-j).toNat).Nonempty := powersetCard_nonempty.mpr hV
  have hF (X : Row a.n) (h : L < j) : private_rank_mean f j X = 0 := by
    unfold private_rank_mean
    apply sum_eq_zero
    intro u _
    have H := (hf.2.2 u).2.2.2.2.2.2.2.2.2.2.1 j h X
    dsimp only at H
    rw [H,mul_zero]
  have hOrd : (pairAvoidingField f j).value b (rankPairRow b hm (U,V)) =
      𝔼 Y ∈ Uᶜ.powersetCard ((b.K : ℤ)+j).toNat,
        𝔼 Z ∈ Vᶜ.powersetCard ((b.g : ℤ)-j).toNat,
          private_rank_mean f j (rankPairRow b hm (Y,Z)) := by
    rw [hidden_field_value_coordinates]
    simp only [pairAvoidingField,avoiding_part_rows_eq]
  have hCont : (pairAvoidingContinuedField f j).value b (rankPairRow b hm (U,V)) =
      𝔼 Y ∈ Uᶜ.powersetCard ((b.K : ℤ)+j).toNat,
        𝔼 Z ∈ Vᶜ.powersetCard ((b.g : ℤ)-j).toNat,
          privateRankContinued f j (rankPairRow b hm (Y,Z)) := by
    rw [hidden_field_value_coordinates]
    simp only [pairAvoidingContinuedField,pairAvoidingField,avoiding_part_rows_eq]
  rw [hCont]
  by_cases h₁ : j ≤ -(M : ℤ)
  · simp only [h₁,ite_true,privateRankContinued,expect_const hUI,expect_const hVI]
  · by_cases h₂ : L < j
    · by_cases hc : (M : ℤ) < j
      · simp only [h₁,h₂,hc,ite_false,ite_true,privateRankContinued,expect_const hUI,expect_const hVI]
      · simp only [h₁,h₂,hc,ite_false,ite_true,privateRankContinued,hOrd,hF _ h₂,
          expect_const hUI,expect_const hVI]
    · have hc : ¬ (M : ℤ) < j := by omega
      simp only [h₁,h₂,hc,ite_false,privateRankContinued,hOrd]

end WindowRanks
