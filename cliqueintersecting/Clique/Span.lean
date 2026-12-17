module
public import Clique.Support
@[expose] public section
noncomputable section
open Finset
namespace Clique
variable {n N k t : ℕ}

def vertices (S : Graph n k) := S.biUnion Subtype.val

lemma small_iff (hn : t ≤ n) (S : Graph n k) :
    small (blocks n k t) S ↔ (vertices S).card ≤ t := by
  constructor
  · rintro ⟨A,hA⟩
    exact (card_le_card (show vertices S ⊆ A.val from
      biUnion_subset.mpr fun d hd => (mem_filter.mp (hA hd)).2)).trans A.property.le
  · intro h
    obtain ⟨V,hv,_,ht⟩ := exists_subsuperset_card_eq (subset_univ (vertices S)) h (by simpa)
    exact ⟨⟨V,ht⟩,fun d hd => mem_filter.mpr ⟨mem_univ _,biUnion_subset.mp hv d hd⟩⟩

lemma small_image (hn : t ≤ n) (hN : t ≤ N) (c : Fin n → Fin N) (S : Graph n k)
    (hs : small (blocks n k t) S) : small (blocks N k t) (quotGraph c S) := by
  apply (small_iff hN _).mpr
  refine le_trans (card_le_card (show vertices (quotGraph c S) ⊆ (vertices S).image c from ?_))
    (card_image_le.trans ((small_iff hn S).mp hs))
  apply biUnion_subset.mpr
  intro e he
  obtain ⟨d,hd,eq⟩ := (mem_filter.mp he).2
  rw [← eq]
  exact image_mono c (fun x hx => mem_biUnion.mpr ⟨d,hd,hx⟩)

lemma witness (hn : t ≤ n) (hN : t ≤ N) (hk : k ≤ t) (S : Graph n k)
    (hs : ¬ small (blocks n k t) S) :
    ∃ V : Finset (Fin n), V.card ≤ 2*t ∧ ∀ c : Fin n → Fin N, Set.InjOn c ↑V →
      ¬ small (blocks N k t) (quotGraph c S) := by
  obtain ⟨R,hr,hmin⟩ := exists_min_image (S.powerset.filter fun R => t < (vertices R).card)
    Finset.card ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      lt_of_not_ge (mt (small_iff hn S).mpr hs)⟩⟩
  obtain ⟨hR,hgt⟩ := mem_filter.mp hr
  have hsub := mem_powerset.mp hR
  have hne : R.Nonempty := by
    by_contra! h
    simp [h,vertices] at hgt
  obtain ⟨d,hd⟩ := hne
  have he : (vertices (R.erase d)).card ≤ t := by
    by_contra! h
    exact (card_erase_lt_of_mem hd).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),h⟩))
  refine ⟨vertices R,?_,?_⟩
  · have eq : vertices R = d.val ∪ vertices (R.erase d) := by
      unfold vertices
      rw [← biUnion_insert,insert_erase hd]
    rw [eq]
    have hu := card_union_le d.val (vertices (R.erase d))
    have := d.property
    omega
  · intro c hi hh
    have h : (vertices R).image c ⊆ vertices (quotGraph c S) := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨e,he',hv'⟩ := mem_biUnion.mp hv
      have inj : Set.InjOn c ↑e.val := hi.mono fun y hy => mem_biUnion.mpr ⟨e,he',hy⟩
      exact mem_biUnion.mpr ⟨⟨e.val.image c,(card_image_of_injOn inj).trans e.property⟩,
        mem_filter.mpr ⟨mem_univ _,e,hsub he',rfl⟩,mem_image_of_mem c hv'⟩
    have hle := (card_le_card h).trans ((small_iff hN _).mp hh)
    rw [card_image_of_injOn hi] at hle
    exact hgt.not_ge hle
end Clique
