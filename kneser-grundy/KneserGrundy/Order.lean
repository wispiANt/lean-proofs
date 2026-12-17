module

public import KneserGrundy.Weight
public import KneserGrundy.Histogram

public section
namespace KneserGrundy
open Finset
variable {N t r : ℕ}

theorem lex_replacement {L : Finset (Finset (Fin N))}
    (ht : t ≤ N) (hu : ∀ a ∈ L, #a = r) (hs : ∀ a ∈ L, ∀ i ∈ a, i.val < t)
    (hc : ∀ a ∈ L, ∀ i j : Fin N, i < j → i ∉ a → j ∈ a → insert i (a.erase j) ∈ L) :
    ∃ I : Finset (Finset (Fin N)),
      (∀ j, #(I.filter fun a => height a ≤ j) ≤ #(L.filter fun a => height a ≤ j)) ∧
      ∀ j, #(I.filter fun a => height a = j) = Finite.hist t r #L j := by
  let D := (univ : Finset (Fin N)).filter fun i => i.val < t
  have hd : #D ≤ t := by
    rw [← card_range t]
    exact card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      Fin.val_injective.injOn
  have hsub : L ⊆ D.powersetCard r := by
    intro s h
    exact mem_powersetCard.mpr ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,hs s h i hi⟩,hu _ h⟩
  have hsize := card_le_card hsub
  rw [card_powersetCard] at hsize
  obtain ⟨I,hI,huI,hsI,hseg,hh⟩ := exists_hist ht (hsize.trans (Nat.choose_le_choose _ hd))
  refine ⟨I,?_,hh⟩
  intro j
  by_cases hj : j ≤ t
  · simp only [height_le]
    exact prefix_distribution hj ht huI hu hsI hs hseg hc hI.le
  · rw [filter_true_of_mem (s := L) (fun a ha => height_le.mpr
        (fun i hi => (hs a ha i hi).trans_le (by omega)))]
    exact (card_filter_le _ _).trans hI.le

end KneserGrundy
