module

public import FranklWangUniform.SmallStar

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {n : ℕ} {Q R : Finset (Fin n)} {F : Family n} {v : Fin n}

theorem link_inter (hr : R.card = 6) (hv : v ∉ R) (ho : ∀ x ∈ R, x < v)
    (hi : PairwiseIntersecting 1 F) (hs : ShiftedIn (insert v R) F) :
    PairwiseIntersecting 1 ((R.powersetCard 2).filter fun A => insert v A ∈ F) := by
  intro A ha B hb
  obtain ⟨ha,hA⟩ := mem_filter.mp ha
  obtain ⟨hb,hB⟩ := mem_filter.mp hb
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
  by_contra! h
  have hn : v ∉ A := fun e => hv (sa e)
  have hn' : v ∉ B := fun e => hv (sb e)
  have hna : A ∉ F := by
    intro he
    have h' := hi _ he _ hB
    rw [inter_insert_of_notMem hn] at h'
    omega
  have hnb : B ∉ F := by
    intro he
    have h' := hi _ he _ hA
    rw [inter_insert_of_notMem hn',inter_comm] at h'
    omega
  have e := (pivotal_conflict hi hs hv ho ⟨hna,hA⟩ ⟨hnb,hB⟩ sa sb h).2.2
  omega

theorem seven_center (hq : Q.card = 7) (hi : PairwiseIntersecting 1 F)
    (hs : ShiftedIn Q F) (hf : 15 ≤ (F ∩ Q.powersetCard 3).card) :
    ∃ x ∈ Q, ∀ A ∈ F ∩ Q.powersetCard 3, x ∈ A := by
  have hne := card_pos.mp (by omega : 0 < Q.card)
  let v := Q.max' hne
  let R := Q.erase v
  have hv : v ∉ R := notMem_erase _ _
  have hvq : v ∈ Q := max'_mem _ _
  have hr : R.card = 6 := by rw [show R = Q.erase v from rfl,card_erase_of_mem hvq,hq]
  have he : insert v R = Q := insert_erase hvq
  have ho : ∀ x ∈ R, x < v := fun x hx =>
    lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hx).2) (mem_erase.mp hx).1
  let E := (R.powersetCard 2).filter fun A => insert v A ∈ F
  have hli : PairwiseIntersecting 1 E := link_inter hr hv ho hi (by rw [he]; exact hs)
  have sub : F ∩ Q.powersetCard 3 ⊆ (F ∩ R.powersetCard 3) ∪ E.image (insert v) := by
    intro A ha
    obtain ⟨ha,hc⟩ := mem_inter.mp ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp hc
    by_cases h : v ∈ A
    · refine mem_union_right _ (mem_image.mpr ⟨A.erase v,mem_filter.mpr ⟨?_,by rwa [insert_erase h]⟩,
        insert_erase h⟩)
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ sa,by rw [card_erase_of_mem h,ca]⟩
    exact mem_union_left _ (mem_inter.mpr ⟨ha,mem_powersetCard.mpr ⟨subset_erase.mpr ⟨sa,h⟩,ca⟩⟩)
  have hi' : PairwiseIntersecting 1 (F ∩ R.powersetCard 3) :=
    fun _ ha _ hb => hi _ (mem_inter.mp ha).1 _ (mem_inter.mp hb).1
  have hu := ekr_on inter_subset_right hi' (by omega)
  rw [hr] at hu
  norm_num [Nat.choose] at hu
  have hle := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have el : 5 ≤ E.card := by omega
  obtain ⟨x,hx,hc,hw⟩ := full_edges (F := E) (filter_subset _ _) hli (by omega) (by omega)
  refine ⟨x,mem_of_mem_erase hx,?_⟩
  intro A ha
  rcases mem_union.mp (sub ha) with h|h
  · obtain ⟨hA,hc⟩ := mem_inter.mp h
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp hc
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (R \ insert x A).card by
      rw [card_sdiff_of_subset (insert_subset hx sa)]
      have := card_insert_le x A
      omega)
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    simp only [mem_insert,not_or] at hn
    have hB := (mem_filter.mp (hw y hy hn.1)).2
    obtain ⟨w,hw⟩ := card_pos.mp (hi _ hA _ hB)
    obtain ⟨hw,he⟩ := mem_inter.mp hw
    have hnv : v ∉ A := fun e => hv (sa e)
    simp only [mem_insert,mem_singleton] at he
    grind
  obtain ⟨B,hB,rfl⟩ := mem_image.mp h
  exact mem_insert_of_mem (hc B hB)

theorem seven_star (hq : Q.card = 7) (hi : PairwiseIntersecting 1 F)
    (hs : ShiftedIn Q F) (hf : 15 ≤ (F ∩ Q.powersetCard 3).card) :
    StarLayer Q F 3 ∧ cliqueLayer Q 3 F = ∅ := by
  obtain ⟨x,hx,h⟩ := seven_center hq hi hs hf
  have sub : F ∩ Q.powersetCard 3 ⊆ ((Q.erase x).powersetCard 2).image (insert x) := by
    intro A ha
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (mem_inter.mp ha).2
    exact mem_image.mpr ⟨A.erase x,mem_powersetCard.mpr ⟨erase_subset_erase _ sa,by
      rw [card_erase_of_mem (h A ha),ca]⟩,insert_erase (h A ha)⟩
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans (by
    rw [card_powersetCard,card_erase_of_mem hx,hq]; exact hf))
  constructor
  · apply star_layer_of_center hs hx (card_pos.mp (by omega)) _ (by omega)
    intro A ha
    refine ⟨fun e => h A (mem_inter.mpr ⟨e,ha⟩),fun e => ?_⟩
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
    apply (mem_inter.mp (show A ∈ F ∩ Q.powersetCard 3 from ?_)).1
    rw [eq]
    exact mem_image.mpr ⟨A.erase x,mem_powersetCard.mpr ⟨erase_subset_erase _ sa,by
      rw [card_erase_of_mem e,ca]⟩,insert_erase e⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro A ha
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  have hx' (z) (hz : z ∈ A) : x ∈ A.erase z := h _ (mem_inter.mpr ⟨hd z hz,
    mem_powersetCard.mpr ⟨(erase_subset _ _).trans sa,by rw [card_erase_of_mem hz,ca]⟩⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.card by omega)
  exact notMem_erase _ _ (hx' x (mem_of_mem_erase (hx' z hz)))

end
end FranklWangUniform.Local
