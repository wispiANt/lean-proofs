module

public import Joined.RemovalCoupling

@[expose] public section

open Finset

namespace WindowRanks

/-- Remove exactly the first d labels of an ordered finite ground set. -/
noncomputable def discardInitial (V : Finset ℕ) (d : ℕ) : Finset ℕ :=
  ((univ : Finset (Fin V.card)).filter fun i => i.val < d).map
    (V.orderEmbOfFin rfl).toEmbedding

theorem discard_initial_subset (V : Finset ℕ) (d : ℕ) : discardInitial V d ⊆ V := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact orderEmbOfFin_mem _ _ _

theorem discard_initial_card (V : Finset ℕ) (d : ℕ) (hd : d ≤ V.card) :
    (discardInitial V d).card = d := by
  unfold discardInitial
  rw [card_map, ← Fintype.card_subtype]
  exact Fintype.card_fin_lt_of_le hd

theorem discard_initial_order (V : Finset ℕ) (d : ℕ) :
    ∀ x ∈ discardInitial V d, ∀ y ∈ V \ discardInitial V d, x < y := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  have hy' := (mem_sdiff.mp hy).1
  rw [← map_orderEmbOfFin_univ V rfl] at hy'
  obtain ⟨j,_,rfl⟩ := mem_map.mp hy'
  apply (V.orderEmbOfFin rfl).strictMono
  have hi' := (mem_filter.mp hi).2
  by_contra h
  have hji : j.val ≤ i.val := le_of_not_gt h
  have hlt : j.val < d := hji.trans_lt hi'
  exact (mem_sdiff.mp hy).2 (mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hlt⟩,rfl⟩)

/-- A downward closed set of bad labels is covered by the removed prefix
as soon as that prefix has at least as many labels. -/
theorem discard_initial_covers_bad (V B : Finset ℕ) (d : ℕ)
    (hB : B ⊆ V) (hBd : B.card ≤ d) (hd : d ≤ V.card)
    (hdown : ∀ x ∈ B, ∀ y ∈ V, y < x → y ∈ B) :
    B ⊆ discardInitial V d := by
  intro x hx
  by_contra hnot
  have hAll : discardInitial V d ⊆ B := by
    intro y hy
    exact hdown x hx y (discard_initial_subset V d hy)
      (discard_initial_order V d y hy x (mem_sdiff.mpr ⟨hB hx,hnot⟩))
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAll,fun he => hnot (he.symm ▸ hx)⟩)
  rw [discard_initial_card V d hd] at hlt
  exact (not_lt_of_ge hBd) hlt

/-- The survivors are a final segment of the ground set, in the order
needed by the uniform replacement coupling. -/
theorem kept_labels_after_initial_removal (V : Finset ℕ) (d : ℕ) (hd : d ≤ V.card) :
    (V \ discardInitial V d).card = V.card-d ∧
      ∀ x ∈ V \ (V \ discardInitial V d), ∀ y ∈ V \ discardInitial V d, x < y := by
  constructor
  · rw [card_sdiff_of_subset (discard_initial_subset V d), discard_initial_card V d hd]
  · intro x hx y hy
    have hx' : x ∈ discardInitial V d := by
      by_contra h
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    exact discard_initial_order V d x hx' y hy

end WindowRanks
