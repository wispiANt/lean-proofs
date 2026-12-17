module
public import FractionalLooms.Masks

@[expose] public section
namespace Loom
open Finset

theorem aSmall (s : Finset Cell) (h : Hits A s) (hc : s.card ≤ 8) : s ∈ B := by
  have hi : (s.image Sigma.fst).card ≤ s.card := card_image_le
  rcases touch_cases s h with hl | ht | ⟨p,hp⟩
  · have := card_filter_le (s.image Sigma.fst) fun i => i.val < 15
    omega
  · omega
  · have := card_le_card hp
    rw [card_star] at this
    exact ⟨p, (eq_of_subset_of_card_le hp (by rw [card_star]; omega)).symm, by omega⟩

-- Pay one cell on each mandatory tile and the remaining cells on full tiles.
private theorem budget (s : Finset Cell) {u : Finset T} (hu : u ⊆ s.image Sigma.fst) :
    u.card + (∑ i ∈ full s, size i) ≤ s.card + (u ∩ full s).card := by
  have hf : fill (full s) ⊆ s := by
    intro x hx
    exact (mem_filter.mp (mem_fill.mp hx)).2 (mem_block.mpr rfl)
  have hsub : u \ full s ⊆ (s \ fill (full s)).image Sigma.fst := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hu ha)
    exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, mt mem_fill.mp hb⟩,rfl⟩
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_sdiff_of_subset hf,card_fill] at hle
  have hcard := card_le_card hf
  rw [card_fill] at hcard
  have := card_sdiff_add_card_inter u (full s)
  omega

-- Four points outside p require four incidences outside p.
private theorem away {v : Finset T} (hv : Spans v) (p : P) :
    4 + (star p ∩ v).card ≤ ∑ i ∈ v, (pts i).card := by
  have hsub : univ.erase p ⊆ v.biUnion (fun i => (pts i).erase p) := by
    intro q hq
    obtain ⟨i,hi,h⟩ := hv q
    exact mem_biUnion.mpr ⟨i,hi,mem_erase.mpr ⟨(mem_erase.mp hq).1,h⟩⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hle
  have e : star p ∩ v = v.filter (fun i => p ∈ pts i) := by
    ext; simp [star, and_comm]
  rw [e, show (v.filter fun i => p ∈ pts i).card = ∑ i ∈ v, if p ∈ pts i then 1 else 0 by simp]
  refine (Nat.add_le_add_right hle _).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · rw [card_erase_add_one ‹_›]
  · rw [erase_eq_of_notMem ‹_›,Nat.add_zero]

theorem jointLower (s : Finset Cell) (ha : Hits A s) (hb : Hits B s) : 15 ≤ s.card := by
  have hv := spans_full hb
  have := incidence hv
  have := card_filter_le (full s) fun i => i.val < 15
  obtain ⟨_,_⟩ := counts (full s)
  rcases touch_cases s ha with hl | ht | ⟨p,hp⟩
  · let u := (s.image Sigma.fst).filter fun i => i.val < 15
    have hbudget := budget s (u := u) (filter_subset _ _)
    have hle : u ∩ full s ⊆ (full s).filter (fun i => i.val < 15) :=
      fun i hi => mem_filter.mpr ⟨(mem_inter.mp hi).2,(mem_filter.mp (mem_inter.mp hi).1).2⟩
    have := card_le_card hle
    unfold u at *
    omega
  · have := budget s (u := s.image Sigma.fst) (Subset.refl _)
    have := card_le_card (inter_subset_right (s₁ := s.image Sigma.fst) (s₂ := full s))
    omega
  · have hbudget := budget s hp
    rw [card_star] at hbudget
    have := away hv p
    omega
end Loom
