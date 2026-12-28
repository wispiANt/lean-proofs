module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- A finite slice of labelled subsets with their revealed part fixed. -/
def sliceWithPrefix {α : Type*} [DecidableEq α] (I O H : Finset α) (k : ℕ) :
    Finset (Finset α) :=
  ((I ∪ O).powersetCard k).filter (fun X => X ∩ I = H)

/-- Conditioning a uniform row on its prefix leaves exactly the uniform
slice of completions of the remaining size. -/
theorem sliceWithPrefix_eq_image {α : Type*} [DecidableEq α] (I O H : Finset α) (k : ℕ)
    (hd : Disjoint I O) (hH : H ⊆ I) (hk : H.card ≤ k) :
    sliceWithPrefix I O H k = (O.powersetCard (k - H.card)).image (H ∪ ·) := by
  ext X
  simp only [sliceWithPrefix, mem_filter, mem_powersetCard, mem_image]
  constructor
  · rintro ⟨⟨hX, hcard⟩, hI⟩
    have hsub : X \ I ⊆ O := by
      intro x hx
      obtain ⟨hxX, hxI⟩ := mem_sdiff.mp hx
      exact (mem_union.mp (hX hxX)).resolve_left hxI
    have hcs : (X \ I).card = k - H.card := by
      have hc := card_sdiff_add_card_inter X I
      rw [hcard, hI] at hc
      omega
    refine ⟨X \ I, ⟨hsub, hcs⟩, ?_⟩
    rw [← hI]
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨T, ⟨hT, hTc⟩, rfl⟩
    have hHT : Disjoint H T := (hd.mono_left hH).mono_right hT
    have hsub : H ∪ T ⊆ I ∪ O := union_subset_union hH hT
    have hInt : (H ∪ T) ∩ I = H := by
      ext x
      simp only [mem_union, mem_inter]
      constructor
      · rintro ⟨hx | hx, hi⟩
        · exact hx
        · exact (disjoint_left.mp hd hi (hT hx)).elim
      · exact fun hx => ⟨Or.inl hx, hH hx⟩
    exact ⟨⟨hsub, by rw [card_union_of_disjoint hHT, hTc]; omega⟩, hInt⟩

/-- Erasing one required label from all sets containing it is a
bijection to the corresponding smaller slice on the remaining labels. -/
theorem tagged_slice_card {α : Type*} [DecidableEq α] (O : Finset α) (k : ℕ)
    (x : α) (hx : x ∈ O) :
    (((O.powersetCard (k + 1)).filter (fun X => x ∈ X)).card) =
      (O.card - 1).choose k := by
  rw [← card_erase_of_mem hx, ← card_powersetCard k]
  refine card_bij' (fun X _ => X.erase x) (fun T _ => insert x T) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hX, hxX⟩ := mem_filter.mp hX
    have ⟨hsub, hc⟩ := mem_powersetCard.mp hX
    apply mem_powersetCard.mpr
    exact ⟨fun y hy => mem_erase.mpr ⟨ne_of_mem_erase hy, hsub (mem_of_mem_erase hy)⟩,
      by rw [card_erase_of_mem hxX, hc, Nat.add_sub_cancel]⟩
  · intro T hT
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hT
    have hxT : x ∉ T := fun h => ne_of_mem_erase (hsub h) rfl
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hx (hsub.trans (erase_subset _ _)), by rw [card_insert_of_notMem hxT, hc]⟩,
      mem_insert_self _ _⟩
  · intro X hX
    exact insert_erase (mem_filter.mp hX).2
  · intro T hT
    exact erase_insert (fun h => ne_of_mem_erase ((mem_powersetCard.mp hT).1 h) rfl)

/-- Exact one-step conditional sampling law for a fixed revealed prefix.
Multiplying by the number of labels remaining keeps the formula valid
when the conditioning fiber is empty. -/
theorem prefix_hit_frequency {α : Type*} [DecidableEq α] (I O H : Finset α) (k : ℕ)
    (hd : Disjoint I O) (hH : H ⊆ I) (hk : H.card ≤ k)
    {x : α} (hx : x ∈ O) :
    ((sliceWithPrefix I O H k).filter (fun X => x ∈ X)).card * O.card =
      (sliceWithPrefix I O H k).card * (k - H.card) := by
  classical
  let R := O.powersetCard (k - H.card)
  have hInj : Set.InjOn (fun T : Finset α => H ∪ T) R := by
    intro A hA B hB hEq
    have hA' := (mem_powersetCard.mp hA).1
    have hB' := (mem_powersetCard.mp hB).1
    ext y
    by_cases hyH : y ∈ H
    · have hn : y ∉ O := fun hy => disjoint_left.mp hd (hH hyH) hy
      exact ⟨fun hy => (hn (hA' hy)).elim, fun hy => (hn (hB' hy)).elim⟩
    · have h := congrArg (fun T : Finset α => y ∈ T) hEq
      simpa [hyH] using h
  have hxH : x ∉ H := fun h => disjoint_left.mp hd (hH h) hx
  rw [sliceWithPrefix_eq_image I O H k hd hH hk]
  change ((R.image (H ∪ ·)).filter (fun X => x ∈ X)).card * O.card =
    (R.image (H ∪ ·)).card * (k - H.card)
  have hFiltered :
      (R.image (H ∪ ·)).filter (fun X => x ∈ X) = (R.filter (fun T => x ∈ T)).image (H ∪ ·) := by
    ext X
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨T, hT, rfl⟩, h⟩
      exact ⟨T, ⟨hT, (mem_union.mp h).resolve_left hxH⟩, rfl⟩
    · rintro ⟨T, ⟨hT, hxT⟩, rfl⟩
      exact ⟨⟨T, hT, rfl⟩, mem_union_right _ hxT⟩
  rw [hFiltered, card_image_of_injOn hInj, card_image_of_injOn (hInj.mono (filter_subset _ _))]
  unfold R
  by_cases hz : k - H.card = 0
  · simp [hz]
  · rw [show k - H.card = (k - H.card - 1) + 1 by omega, tagged_slice_card _ _ _ hx,
      card_powersetCard]
    have hO : O.card - 1 + 1 = O.card := by have := card_pos.mpr ⟨x, hx⟩; omega
    simpa [hO, Nat.mul_comm] using Nat.add_one_mul_choose_eq (O.card - 1) (k - H.card - 1)

end WindowRanks
