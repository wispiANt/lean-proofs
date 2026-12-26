module

public import CancellativeFive.Weighted

@[expose] public section

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}

omit [Fintype V] in
/-- Among five edges on eight vertices, every edge must have a partner
whose union with it is the whole eight-set. Otherwise cancellation would
inject the four remaining edges into the three possible missing points. -/
private theorem eight_partner (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (S : Finset V) (hs : S.card = 8) {G : Finset (Finset V)}
    (hg : G ⊆ H.filter fun E => E ⊆ S) (hn : G.card = 5)
    (E : Finset V) (he : E ∈ G) : ∃ F ∈ G, E ∪ F = S := by
  obtain ⟨heH, heS⟩ := mem_filter.mp (hg he)
  have ce := hc.1 E heH
  by_contra h
  have sub : ((G.erase E).image (fun F => E ∪ F)) ⊆ (S \ E).image S.erase := by
    intro A ha
    obtain ⟨F, hf, rfl⟩ := mem_image.mp ha
    obtain ⟨hne, hfG⟩ := mem_erase.mp hf
    obtain ⟨hfH, hfS⟩ := mem_filter.mp (hg hfG)
    have cf := hc.1 F hfH
    have hi : (E ∩ F).card < 4 :=
      lt_of_not_ge fun h4 => hne (hu E heH F hfH h4).symm
    have hsub : E ∪ F ⊆ S := union_subset heS hfS
    have hlt := card_lt_card (show E ∪ F ⊂ S from
      ⟨hsub, fun hr => h ⟨F, hfG, Subset.antisymm hsub hr⟩⟩)
    have c : (S \ (E ∪ F)).card = 1 := by
      rw [card_sdiff_of_subset hsub]
      have := card_union_add_card_inter E F
      omega
    obtain ⟨i, hi⟩ := card_eq_one.mp c
    have him := mem_sdiff.mp (show i ∈ S \ (E ∪ F) by simp [hi])
    refine mem_image.mpr ⟨i, mem_sdiff.mpr ⟨him.1, fun hE =>
      him.2 (mem_union.mpr (.inl hE))⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨hne, hjS⟩ := mem_erase.mp hj
      by_contra hj'
      have hjm : j ∈ S \ (E ∪ F) := mem_sdiff.mpr ⟨hjS, hj'⟩
      rw [hi, mem_singleton] at hjm
      exact hne hjm
    · rw [card_erase_of_mem him.1]
      omega
  have inj : Set.InjOn (fun F => E ∪ F) ↑(G.erase E) := by
    intro F hf A ha heq
    exact hc.2 E heH F (mem_filter.mp (hg (mem_erase.mp hf).2)).1
      A (mem_filter.mp (hg (mem_erase.mp ha).2)).1 heq
  have cb := (card_le_card sub).trans card_image_le
  rw [card_image_of_injOn inj, card_erase_of_mem he, card_sdiff_of_subset heS] at cb
  omega

omit [Fintype V] in
/-- Deleting a pair of partners preserves the partner condition. -/
private theorem eight_delete (hc : Canc H) (S : Finset V) (hs : S.card = 8)
    {G : Finset (Finset V)} (hg : G ⊆ H) (hp : ∀ E ∈ G, ∃ F ∈ G, E ∪ F = S)
    (hn : 0 < G.card) :
    ∃ J ⊆ H, J.card = G.card - 2 ∧ ∀ E ∈ J, ∃ F ∈ J, E ∪ F = S := by
  obtain ⟨A, ha⟩ := card_pos.mp hn
  obtain ⟨B, hb, hab⟩ := hp A ha
  have hba : B ≠ A := by
    intro h
    rw [h, union_idempotent] at hab
    have := hc.1 A (hg ha)
    rw [hab] at this
    omega
  refine ⟨(G.erase A).erase B, ((erase_subset _ _).trans (erase_subset _ _)).trans hg,
    ?_, ?_⟩
  · rw [card_erase_of_mem (mem_erase.mpr ⟨hba, hb⟩), card_erase_of_mem ha]
    omega
  intro E he
  obtain ⟨heb, he'⟩ := mem_erase.mp he
  obtain ⟨hea, heG⟩ := mem_erase.mp he'
  obtain ⟨F, hf, hef⟩ := hp E heG
  refine ⟨F, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hf⟩⟩, hef⟩
  · intro h
    rw [h, union_comm] at hef
    exact hea (hc.2 B (hg hb) E (hg heG) A (hg ha)
      (hef.trans (by rw [union_comm B A, hab])))
  · intro h
    rw [h, union_comm] at hef
    exact heb (hc.2 A (hg ha) E (hg heG) B (hg hb) (hef.trans hab.symm))

set_option linter.unusedSectionVars false in
/-- Any eight vertices span at most four edges. -/
theorem eight (hc : Canc H)
    (hu : ∀ E ∈ H, ∀ F ∈ H, 4 ≤ (E ∩ F).card → E = F)
    (S : Finset V) (hs : S.card = 8) : (H.filter fun E => E ⊆ S).card ≤ 4 := by
  by_contra! h
  obtain ⟨G, hg, hn⟩ := exists_subset_card_eq (s := H.filter fun E => E ⊆ S)
    (n := 5) (by omega)
  have hp := eight_partner hc hu S hs hg hn
  obtain ⟨J, hj, cj, pj⟩ := eight_delete hc S hs (hg.trans (filter_subset _ _)) hp (by omega)
  obtain ⟨K, hk, ck, pk⟩ := eight_delete hc S hs hj pj (by omega)
  obtain ⟨A, hA⟩ := card_eq_one.mp (show K.card = 1 by omega)
  obtain ⟨B, hB, huAB⟩ := pk A (by simp [hA])
  rw [hA, mem_singleton] at hB
  rw [hB, union_idempotent] at huAB
  have := hc.1 A (hk (by simp [hA]))
  rw [huAB] at this
  omega

end CancellativeFive.Weighted
