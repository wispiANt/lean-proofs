module

public import Joined.FiniteHistoryAverage
public import Joined.HiddenFieldCoordinates
public import Joined.HiddenFieldTower
public import Joined.OrderHistoryTransport

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem expect_supersets_by_extensions {n k d : ℕ} (X : Row n)
    (hk : X.card = k) (hkd : k ≤ d) (g : Row n → ℝ) :
    (𝔼 Y ∈ (slice n d).filter (X ⊆ ·), g Y) =
      𝔼 A ∈ Xᶜ.powersetCard (d-k), g (X ∪ A) := by
  refine expect_nbij' (fun Y : Row n => Y \ X) (fun A : Row n => X ∪ A) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    obtain ⟨hY,hSub⟩ := mem_filter.mp hY
    refine mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,?_⟩
    rw [card_sdiff_of_subset hSub,(mem_powersetCard.mp hY).2,hk]
  · intro A hA
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hA
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,subset_union_left⟩
    rw [card_union_of_disjoint (disjoint_compl_right.mono_right hSub),hCard,hk]
    omega
  · exact fun Y hY => union_sdiff_of_subset (mem_filter.mp hY).2
  · intro A hA
    have hD := disjoint_compl_right.mono_right (mem_powersetCard.mp hA).1
    ext x
    simp only [mem_sdiff,mem_union]
    have h : x ∈ A → x ∉ X := fun ha hx => disjoint_left.mp hD hx ha
    tauto
  · intro Y hY
    rw [union_sdiff_of_subset (mem_filter.mp hY).2]

theorem expect_containing_extensions_with_test {n k d : ℕ}
    (X U : Row n) (hU : Disjoint X U) (hX : X.card = k) (hd : k ≤ d) (g : Row n → ℝ) :
    (𝔼 Y ∈ hiddenPartRows .contains d (X ∪ U), g Y) =
      𝔼 A ∈ (Xᶜ.powersetCard (d-k)).filter (U ⊆ ·), g (X ∪ A) := by
  classical
  have hU' (A : Row n) : X ∪ U ⊆ X ∪ A ↔ U ⊆ A := by
    rw [union_subset_iff]
    constructor
    · intro h x hx
      rcases mem_union.mp (h.2 hx) with hX | hA
      · exact (disjoint_left.mp hU hX hx).elim
      · exact hA
    · exact fun h => ⟨subset_union_left,fun _ hx => mem_union_right _ (h hx)⟩
  refine expect_nbij' (fun Y : Row n => Y \ X) (fun A : Row n => X ∪ A) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    have hY' : Y ∈ (slice n d).filter ((X ∪ U) ⊆ ·) := by simpa [hiddenPartRows] using hY
    obtain ⟨hY,hSub⟩ := mem_filter.mp hY'
    have hSubX := subset_union_left.trans hSub
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2,?_⟩,?_⟩
    · rw [card_sdiff_of_subset hSubX,(mem_powersetCard.mp hY).2,hX]
    · intro x hx
      exact mem_sdiff.mpr ⟨hSub (mem_union_right _ hx),fun h => disjoint_left.mp hU h hx⟩
  · intro A hA
    obtain ⟨hA,hSub⟩ := mem_filter.mp hA
    obtain ⟨hA',hCard⟩ := mem_powersetCard.mp hA
    simp only [hiddenPartRows,mem_filter,hU']
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,hSub⟩
    rw [card_union_of_disjoint (disjoint_compl_right.mono_right hA'),hX,hCard]
    omega
  · intro Y hY
    have hSub := (mem_filter.mp (show Y ∈ (slice n d).filter ((X ∪ U) ⊆ ·) by
      simpa [hiddenPartRows] using hY)).2
    exact union_sdiff_of_subset (subset_union_left.trans hSub)
  · intro A hA
    have hD := disjoint_compl_right.mono_right (mem_powersetCard.mp (mem_filter.mp hA).1).1
    ext x
    simp only [mem_sdiff,mem_union]
    have h : x ∈ A → x ∉ X := fun ha hx => disjoint_left.mp hD hx ha
    tauto
  · intro Y hY
    have hSub := (mem_filter.mp (show Y ∈ (slice n d).filter ((X ∪ U) ⊆ ·) by
      simpa [hiddenPartRows] using hY)).2
    rw [union_sdiff_of_subset (subset_union_left.trans hSub)]

/-- On the actual observation slice, the containing field is unchanged
on average by extending the observation to a larger prescribed size. -/
theorem hidden_part_containing_tower {n k l d : ℕ} (X : Row n)
    (hX : X.card = k) (hkl : k ≤ l) (hld : l ≤ d) (g : Row n → ℝ) :
    (𝔼 U ∈ (slice n l).filter (X ⊆ ·),
      𝔼 A ∈ hiddenPartRows .contains d U, g A) =
    𝔼 A ∈ hiddenPartRows .contains d X, g A := by
  classical
  have hkd := hkl.trans hld
  rw [expect_supersets_by_extensions X hX hkl]
  have hField (U : Row n) (hU : U ∈ Xᶜ.powersetCard (l-k)) :
      (𝔼 A ∈ hiddenPartRows .contains d (X ∪ U), g A) =
        𝔼 A ∈ (Xᶜ.powersetCard (d-k)).filter (U ⊆ ·), g (X ∪ A) :=
    expect_containing_extensions_with_test X U
      (disjoint_compl_right.mono_right (mem_powersetCard.mp hU).1) hX hkd g
  rw [expect_congr rfl hField,containing_field_tower_finite Xᶜ _ _ (by omega)]
  have h := expect_containing_extensions_with_test X ∅ (by simp) hX hkd g
  simpa using h.symm

theorem expect_avoiding_extensions_with_test {n d : ℕ}
    (X U : Row n) (g : Row n → ℝ) :
    (𝔼 A ∈ hiddenPartRows .avoids d (X ∪ U), g A) =
      𝔼 A ∈ (Xᶜ.powersetCard d).filter (Disjoint U), g A := by
  have hSets : hiddenPartRows .avoids d (X ∪ U) =
      (Xᶜ.powersetCard d).filter (Disjoint U) := by
    ext A
    simp only [hiddenPartRows,mem_filter,slice,mem_powersetCard,subset_univ,
      true_and,disjoint_union_left]
    have h : A ⊆ Xᶜ ↔ Disjoint X A := by
      rw [disjoint_left]
      exact ⟨fun h x hx ha => mem_compl.mp (h ha) hx, fun h x hx =>
        mem_compl.mpr (fun hX => h hX hx)⟩
    rw [h]
    tauto
  rw [hSets]

/-- The corresponding tower relation for an actual avoiding field,
under the available-population bound. -/
theorem hidden_part_avoiding_tower {n k l d : ℕ} (X : Row n)
    (hX : X.card = k) (hkl : k ≤ l) (hl : l+d ≤ n) (g : Row n → ℝ) :
    (𝔼 U ∈ (slice n l).filter (X ⊆ ·),
      𝔼 A ∈ hiddenPartRows .avoids d U, g A) =
    𝔼 A ∈ hiddenPartRows .avoids d X, g A := by
  rw [expect_supersets_by_extensions X hX hkl]
  simp only [expect_avoiding_extensions_with_test]
  rw [avoiding_field_tower_finite Xᶜ _ _ (by rw [card_compl,Fintype.card_fin,hX]; omega)]
  have h := expect_avoiding_extensions_with_test (d := d) X ∅ g
  simpa using h.symm

private theorem prefix_card_of_feasible_rank {n k : ℕ}
    (e : Equiv.Perm (Fin n)) (hk : k ≤ n) : (orderedPrefix e k).card = k := by
  change (univ.filter fun x => (e.symm x).val < k).card = k
  exact prefix_permutation_card e hk

open Classical in
theorem finite_history_unweighted_expect {Ω H : Type*} [Fintype Ω]
    (F : Ω → ℝ) (h : Ω → H) (x : Ω) :
    finiteHistoryAverage (fun _ => 1) F h x =
      𝔼 y ∈ univ.filter (fun y => h y = h x), F y := by
  classical
  rw [expect_eq_sum_div_card]
  simp [finiteHistoryAverage,nsmul_eq_mul]

/-- For a containing or avoiding part, evaluation on the current
prefix is exactly the conditional mean of the terminal field given the
complete observed order history. -/
theorem hidden_part_order_history_mean {n k l d : ℕ} (mode : HiddenFieldMode)
    (hkl : k ≤ l) (hl : l ≤ n)
    (hFit : HiddenFieldMode.rec (motive := fun _ => Prop) (l ≤ d) (l+d ≤ n) mode)
    (g : Row n → ℝ) (e : Equiv.Perm (Fin n)) :
    finiteHistoryAverage (fun _ => 1)
      (fun π => 𝔼 A ∈ hiddenPartRows mode d (orderedPrefix π l), g A)
      (finiteOrderHistory k) e =
    𝔼 A ∈ hiddenPartRows mode d (orderedPrefix e k), g A := by
  rw [finite_history_unweighted_expect]
  have H := order_history_terminal_uniform hkl hl e
    (fun U => 𝔼 A ∈ hiddenPartRows mode d U, g A)
  refine (expect_congr (by ext y; simp only [mem_filter]) (fun _ _ => rfl)).trans (H.trans ?_)
  have hk := prefix_card_of_feasible_rank e (hkl.trans hl)
  cases mode
  · exact hidden_part_containing_tower (orderedPrefix e k) hk hkl hFit g
  · exact hidden_part_avoiding_tower (orderedPrefix e k) hk hkl hFit g

end WindowRanks
