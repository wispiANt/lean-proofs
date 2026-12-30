module
public import Ekns.Count

@[expose] public section
namespace EKNS
open Finset

def shift (i : I) (s : Mask) := s.map (Equiv.addRight i).toEmbedding

@[simp] theorem shift_card (i : I) (s : Mask) : (shift i s).card = s.card := card_map _

theorem shift_shift (i j : I) (s : Mask) : shift i (shift j s) = shift (j+i) s := by
  unfold shift
  rw [map_map]
  congr 1
  ext x : 1
  exact add_assoc x j i

theorem shift_compl (i : I) (s : Mask) : shift i sᶜ = (shift i s)ᶜ := by
  ext
  simp [shift,mem_map_equiv]

def D (i : I) := shift i {0,1,3}
def E (i : I) := shift i {2,6}
def fours : Finset Mask :=
  univ.biUnion fun i : I => ({shift i {0,1,2,4}, shift i {0,1,3,4}, shift i {0,1,3,5}} : Finset Mask)
def deleted : Finset Mask := univ.image fun i => (D i)ᶜ
def keep := (fours ∪ high) \ deleted

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
theorem four_card : fours.card = 24 := by decide +kernel
theorem four_size : ∀ s ∈ fours, s.card = 4 := by decide +kernel
theorem four_meet : ∀ s ∈ fours, ∀ t ∈ fours, ∃ i ∈ s, i ∈ t := by decide +kernel
theorem four_D : ∀ s ∈ fours, ∀ j, ∃ i ∈ s, i ∈ D j := by decide +kernel
theorem added_meet : ∀ i j, (∃ l ∈ D i, l ∈ D j) ∨ (∃ l ∈ E i, l ∈ E j) := by decide +kernel
theorem D_inj : Function.Injective D := by
  change ∀ ⦃i j : I⦄, D i = D j → i = j
  decide +kernel
theorem D_size : ∀ i, (D i).card = 3 := by decide +kernel
theorem DE_size : ∀ i, (D i ∪ E i).card = 5 := by decide +kernel
theorem DE_dis : ∀ i, Disjoint (D i) (E i) := by decide +kernel
theorem del_card : deleted.card = 8 := by decide +kernel
end

theorem del_size (s) (h : s ∈ deleted) : s.card = 5 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rw [card_compl,D_size,Fintype.card_fin]

theorem keep_size (s) (h : s ∈ keep) : 4 ≤ s.card := by
  rcases mem_union.mp (mem_sdiff.mp h).1 with f|g
  · exact (four_size _ f).ge
  exact le_trans (by decide : 4 ≤ 5) (mem_high.mp g)

theorem keep_shift (i : I) (s) (hs : s ∈ keep) : shift i s ∈ keep := by
  obtain ⟨h,nd⟩ := mem_sdiff.mp hs
  apply mem_sdiff.mpr
  constructor
  · rcases mem_union.mp h with f|g
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp f
      apply mem_union_left
      refine mem_biUnion.mpr ⟨j+i,mem_univ _,?_⟩
      simp only [mem_insert, mem_singleton] at hj ⊢
      rcases hj with rfl|rfl|rfl <;> simp [shift_shift]
    exact mem_union_right _ (mem_high.mpr (by rwa [shift_card, ← mem_high]))
  intro bad
  obtain ⟨j,_,hj⟩ := mem_image.mp bad
  apply nd
  refine mem_image.mpr ⟨j-i,mem_univ _,?_⟩
  apply map_injective (Equiv.addRight i).toEmbedding
  change shift i (D (j-i))ᶜ = shift i s
  rw [shift_compl,D,shift_shift,sub_add_cancel]
  exact hj

theorem big_meet {s t : Mask} (h : 8 < s.card + t.card) : ∃ i ∈ s, i ∈ t := by
  by_contra! hn
  have d : Disjoint s t := disjoint_left.mpr hn
  have a := card_le_univ (s ∪ t)
  rw [card_union_of_disjoint d,Fintype.card_fin] at a
  omega

theorem keep_meet (s) (hs : s ∈ keep) (t) (ht : t ∈ keep) : ∃ i ∈ s, i ∈ t := by
  have a := keep_size _ hs
  have b := keep_size _ ht
  rcases mem_union.mp (mem_sdiff.mp hs).1 with f|g
  · rcases mem_union.mp (mem_sdiff.mp ht).1 with u|v
    · exact four_meet _ f _ u
    have := mem_high.mp v
    exact big_meet (by omega)
  have := mem_high.mp g
  exact big_meet (by omega)

theorem keep_D (s) (hs : s ∈ keep) (j : I) : ∃ i ∈ s, i ∈ D j := by
  obtain ⟨h,nd⟩ := mem_sdiff.mp hs
  rcases mem_union.mp h with f|g
  · exact four_D _ f j
  by_contra! hn
  have eq : s = (D j)ᶜ := eq_of_subset_of_card_le
    (fun i hi => mem_compl.mpr (hn i hi)) (by
      rw [card_compl,D_size,Fintype.card_fin]
      exact mem_high.mp g)
  exact nd (mem_image.mpr ⟨j,mem_univ _,eq.symm⟩)
