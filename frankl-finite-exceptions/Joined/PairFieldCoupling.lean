module

public import Joined.HiddenFieldCoordinates
public import Joined.HiddenPartTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem hidden_avoiding_rows_eq {n d : ℕ} (X : Row n) :
    hiddenPartRows .avoids d X = Xᶜ.powersetCard d := by
  ext Y
  simp only [hiddenPartRows,mem_filter,slice,mem_powersetCard,subset_univ,true_and]
  have H : Disjoint X Y ↔ Y ⊆ Xᶜ := by
    rw [disjoint_left]
    exact ⟨fun h x hx => mem_compl.mpr (fun hX => h hX hx),
      fun h x hx hy => mem_compl.mp (h hy) hx⟩
  rw [H,and_comm]

private theorem hidden_containing_rows_eq {n d : ℕ} (X : Row n) :
    hiddenPartRows .contains d X = (slice n d).filter (X ⊆ ·) := by
  ext Y
  simp only [hiddenPartRows,mem_filter]

/-- Given the observed row, adjoining a uniformly drawn disjoint row
produces the uniform containing aggregate with exactly those combined
part sizes. -/
theorem pair_containing_field_as_disjoint_union {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F : HiddenField a) (hF : F.mode = .contains) (X : RowPair b.m b.N)
    (hI : X.1.card ≤ F.insideSize) (hO : X.2.card ≤ F.outsideSize) :
    F.value b (rankPairRow b hm X) =
      𝔼 U ∈ X.1ᶜ.powersetCard (F.insideSize-X.1.card),
      𝔼 V ∈ X.2ᶜ.powersetCard (F.outsideSize-X.2.card),
        F.test (rankPairRow b hm (X.1 ∪ U,X.2 ∪ V)) := by
  rw [hidden_field_value_coordinates,hF,hidden_containing_rows_eq,hidden_containing_rows_eq]
  rw [expect_supersets_by_extensions X.1 rfl hI (fun Y =>
    𝔼 Z ∈ (slice b.N F.outsideSize).filter (X.2 ⊆ ·), F.test (rankPairRow b hm (Y,Z)))]
  exact expect_congr rfl fun U _ => expect_supersets_by_extensions X.2 rfl hO _

private theorem abs_expect_le_expect_abs {Ω : Type*} (S : Finset Ω) (f : Ω → ℝ) :
    |(𝔼 x ∈ S, f x)| ≤ 𝔼 x ∈ S, |f x| := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,abs_div,abs_of_nonneg (Nat.cast_nonneg S.card : (0 : ℝ) ≤ (S.card : ℝ))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs f S) (Nat.cast_nonneg _)

/-- The first-stop field comparison uses the same disjoint draw for the
aggregate test and for the test of the other row. -/
theorem pair_field_difference_from_same_draw {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (F G : HiddenField a) (hF : F.mode = .contains) (hG : G.mode = .avoids)
    (X : RowPair b.m b.N)
    (hI : F.insideSize = X.1.card+G.insideSize)
    (hO : F.outsideSize = X.2.card+G.outsideSize) :
    |F.value b (rankPairRow b hm X)-G.value b (rankPairRow b hm X)| ≤
      𝔼 U ∈ X.1ᶜ.powersetCard G.insideSize, 𝔼 V ∈ X.2ᶜ.powersetCard G.outsideSize,
        |F.test (rankPairRow b hm (X.1 ∪ U,X.2 ∪ V))-G.test (rankPairRow b hm (U,V))| := by
  rw [pair_containing_field_as_disjoint_union b hm F hF X (by omega) (by omega),
    hidden_field_value_coordinates,hG,hidden_avoiding_rows_eq,hidden_avoiding_rows_eq,hI,hO,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,← expect_sub_distrib]
  simp_rw [← expect_sub_distrib]
  refine (abs_expect_le_expect_abs _ _).trans ?_
  exact expect_le_expect (fun _ _ => abs_expect_le_expect_abs _ _)

end WindowRanks
