module

public import FranklWangUniform.LargeLocal

@[expose] public section

namespace FranklWangUniform.Local
open Finset
noncomputable section
variable {n : ℕ} {Q : Finset (Fin n)} {F : Family n} {x : Fin n}

theorem edge_center (hu : F ⊆ Q.powersetCard 2) (hi : PairwiseIntersecting 1 F)
    (he : 4 ≤ F.card) : ∃ x ∈ Q, ∀ A ∈ F, x ∈ A := by
  have hit (A) (ha : A ∈ F) (B) (hb : B ∈ F) : ∃ z, z ∈ A ∧ z ∈ B := by
    obtain ⟨z,hz⟩ := card_pos.mp (hi _ ha _ hb)
    exact ⟨z,mem_inter.mp hz⟩
  obtain ⟨A,ha⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hu ha)
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  by_contra! hn
  obtain ⟨B,hb,hxb⟩ := hn x (hs (by simp))
  obtain ⟨C,hc,hyc⟩ := hn y (hs (by simp))
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (hu hb)).2
  obtain ⟨c,d,hcd,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (hu hc)).2
  have u := hit _ ha _ hb
  have v := hit _ ha _ hc
  have w := hit _ hb _ hc
  have sub : F ⊆ (insert x ({a,b} : Finset (Fin n))).powersetCard 2 := by
    intro D hd
    have h := (mem_powersetCard.mp (hu hd)).2
    refine mem_powersetCard.mpr ⟨?_,h⟩
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
    have s := hit _ ha _ hd
    have t := hit _ hb _ hd
    have r := hit _ hc _ hd
    intro z hz
    simp only [mem_insert,mem_singleton] at u v w s t r hz hxb hyc ⊢
    grind
  have e := card_le_card sub
  rw [card_powersetCard,card_insert_of_notMem hxb,card_pair hab] at e
  norm_num [Nat.choose] at e
  omega

theorem full_edges (hu : F ⊆ Q.powersetCard 2) (hi : PairwiseIntersecting 1 F)
    (he : 4 ≤ F.card) (hc : Q.card-1 ≤ F.card) :
    ∃ x ∈ Q, (∀ A ∈ F, x ∈ A) ∧ ∀ y ∈ Q, y ≠ x → ({x,y} : Finset (Fin n)) ∈ F := by
  obtain ⟨x,hx,h⟩ := edge_center hu hi he
  have sub : F ⊆ (Q.erase x).image (fun y => ({x,y} : Finset (Fin n))) := by
    intro A ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hu ha)
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
    rcases mem_insert.mp (h _ ha) with rfl|e
    · exact mem_image.mpr ⟨b,mem_erase.mpr ⟨hab.symm,hs (by simp)⟩,rfl⟩
    have e' := mem_singleton.mp e
    subst b
    exact mem_image.mpr ⟨a,mem_erase.mpr ⟨hab,hs (by simp)⟩,pair_comm _ _⟩
  have eq := eq_of_subset_of_card_le sub (card_image_le.trans (by rw [card_erase_of_mem hx]; exact hc))
  exact ⟨x,hx,h,fun y hy hn => eq.symm ▸ mem_image.mpr ⟨y,mem_erase.mpr ⟨hn,hy⟩,rfl⟩⟩

theorem star_layer_of_center {l : ℕ} (hs : ShiftedIn Q F) (hx : x ∈ Q)
    (hc : (F ∩ Q.powersetCard l).Nonempty)
    (h : ∀ A ∈ Q.powersetCard l, A ∈ F ↔ x ∈ A) (hl : l < Q.card) :
    StarLayer Q F l := by
  refine ⟨{x},card_singleton _,⟨singleton_subset_iff.mpr hx,?_⟩,?_⟩
  · intro i hi y hy
    obtain rfl := mem_singleton.mp hi
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have ne : y ≠ i := mt mem_singleton.mpr hn
    by_contra! hle
    obtain ⟨A,ha⟩ := hc
    obtain ⟨ha,hA⟩ := mem_inter.mp ha
    obtain ⟨ha',hc'⟩ := mem_powersetCard.mp hA
    have hxA := (h A hA).mp ha
    have pos := card_pos.mpr (show A.Nonempty from ⟨i,hxA⟩)
    obtain ⟨B,hB,hcB⟩ := exists_subset_card_eq (show l ≤ (Q.erase y).card by
      rw [card_erase_of_mem hy]; omega)
    have aux : ∃ C ∈ Q.powersetCard l, i ∈ C ∧ y ∉ C := by
      by_cases hi : i ∈ B
      · exact ⟨B,mem_powersetCard.mpr ⟨hB.trans (erase_subset _ _),hcB⟩,hi,
          fun e => notMem_erase _ _ (hB e)⟩
      obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < B.card)
      exact ⟨insert i (B.erase z),mem_powersetCard.mpr ⟨insert_subset hx
        ((erase_subset _ _).trans (hB.trans (erase_subset _ _))),by
          rw [card_insert_of_notMem (fun e => hi (mem_of_mem_erase e)),card_erase_of_mem hz]; omega⟩,
        mem_insert_self _ _,fun e => notMem_erase _ _ (hB (mem_of_mem_erase
          ((mem_insert.mp e).resolve_left ne)))⟩
    obtain ⟨C,hC,hic,hyc⟩ := aux
    have hd := hs _ ((h _ hC).mpr hic) _ hy _ hic (lt_of_le_of_ne hle ne) hyc
    obtain ⟨hs',hc''⟩ := mem_powersetCard.mp hC
    have e := (h _ (mem_powersetCard.mpr ⟨insert_subset hy ((erase_subset _ _).trans hs'),by
      rw [card_insert_of_notMem (fun e => hyc (mem_of_mem_erase e)),card_erase_of_mem hic]; omega⟩)).mp hd
    simp [ne.symm] at e
  ext A
  by_cases ha : A ∈ Q.powersetCard l
  · simp [ha,h _ ha]
  simp [ha]

end
end FranklWangUniform.Local
