module

public import FranklWangUniform.FirstFailure

@[expose] public section

namespace FranklWangUniform
open Finset
noncomputable section

/-- Transport an intersecting uniform family to a labelled ground set. -/
theorem relabel {n a m t : ℕ} {Q : Finset (Fin n)} {F : Family n}
    (hc : Q.card = m) (hu : F ⊆ Q.powersetCard a) (hi : PairwiseIntersecting t F) :
    ∃ G : Family m, Uniform a G ∧ PairwiseIntersecting t G ∧ G.card = F.card := by
  subst m
  let e : Q ≃ Fin Q.card := Fintype.equivFinOfCardEq (Fintype.card_coe Q)
  let f : Fin Q.card ↪ Fin n := ⟨fun i => (e.symm i).val, fun _ _ h =>
    e.symm.injective (Subtype.ext h)⟩
  let g (S : Finset (Fin n)) := univ.filter fun i => f i ∈ S
  have hg (S) (h : S ∈ F) : (g S).map f = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      let y : Q := ⟨x,(mem_powersetCard.mp (hu h)).1 hx⟩
      have he : f (e y) = x := by exact congrArg Subtype.val (e.symm_apply_apply y)
      exact mem_map.mpr ⟨e y, mem_filter.mpr ⟨mem_univ _, he ▸ hx⟩, he⟩
  have hinj : Set.InjOn g F := fun A ha B hb he =>
    (hg A ha).symm.trans ((congrArg (map f) he).trans (hg B hb))
  refine ⟨F.image g, ?_, ?_, card_image_iff.mpr hinj⟩
  · intro X hx
    apply mem_layer.mpr
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    rw [← card_map (f := f),hg A ha]
    exact (mem_powersetCard.mp (hu ha)).2
  · intro X hx Y hy
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
    have h := hi A ha B hb
    rw [← hg A ha, ← hg B hb, ← map_inter, card_map] at h
    exact h

/-- EKR on a subset, retaining the ambient labels. -/
theorem ekr_on {n a : ℕ} {Q : Finset (Fin n)} {F : Family n}
    (hu : F ⊆ Q.powersetCard a) (hi : PairwiseIntersecting 1 F)
    (hs : 2*a ≤ Q.card) : F.card ≤ (Q.card - 1).choose (a - 1) := by
  obtain ⟨G,hG,hI,he⟩ := relabel rfl hu hi
  rw [← he]
  apply erdos_ko_rado _ (fun _ h => mem_layer.mp (hG h)) (by omega)
  intro A ha B hb hd
  have h := hI A ha B hb
  rw [disjoint_iff_inter_eq_empty.mp hd,card_empty] at h
  omega

namespace TailData
variable {p : EndpointParameters} (T : TailData p)

def failures (R : Finset (Fin p.n)) :=
  if R ∈ T.legal then 0 else (R.filter fun v => R.erase v ∈ T.legal).card

/-- Pairs (R,v) with forbidden predecessor correspond to extensions of
a forbidden set one rank below. -/
theorem pred_count (Q : Finset (Fin p.n)) (i : ℕ) :
    (∑ R ∈ Q.powersetCard (i+1) \ T.legal,
      (R.filter fun v => R.erase v ∉ T.legal).card) =
    (Q.powersetCard i \ T.legal).card * (Q.card - i) := by
  let A := Q.powersetCard (i+1) \ T.legal
  let B := Q.powersetCard i \ T.legal
  let s (R : Finset (Fin p.n)) := R.filter fun v => R.erase v ∉ T.legal
  have rhs : (B.sigma fun S => Q \ S).card = B.card * (Q.card-i) := by
    rw [card_sigma]
    refine (sum_congr rfl (g := fun _ => Q.card - i) ?_).trans (by simp)
    intro S hS
    obtain ⟨hs,he⟩ := mem_powersetCard.mp (mem_sdiff.mp hS).1
    rw [card_sdiff_of_subset hs, he]
  change (∑ R ∈ A, (s R).card) = B.card * (Q.card-i)
  rw [← card_sigma, ← rhs]
  refine card_bij' (fun z _ => ⟨z.1.erase z.2,z.2⟩)
    (fun z _ => ⟨insert z.2 z.1,z.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨R,v⟩ hz
    obtain ⟨hR,hv⟩ := mem_sigma.mp hz
    obtain ⟨hs,he⟩ := mem_powersetCard.mp (mem_sdiff.mp hR).1
    obtain ⟨hv,hn⟩ := mem_filter.mp hv
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans hs, by rw [card_erase_of_mem hv,he]; simp⟩,hn⟩,
      mem_sdiff.mpr ⟨hs hv,notMem_erase _ _⟩⟩
  · rintro ⟨S,v⟩ hz
    obtain ⟨hS,hv⟩ := mem_sigma.mp hz
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hS
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hs
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hv hs, by rw [card_insert_of_notMem hv',he]⟩,
      fun h => hn (T.legal_down h (subset_insert _ _))⟩,
      mem_filter.mpr ⟨mem_insert_self _ _,by rwa [erase_insert hv']⟩⟩
  · rintro ⟨R,v⟩ hz
    simp only [insert_erase (mem_filter.mp (mem_sigma.mp hz).2).1]
  · rintro ⟨S,v⟩ hz
    simp only [erase_insert (mem_sdiff.mp (mem_sigma.mp hz).2).2]

theorem count_failures (Q : Finset (Fin p.n)) (i : ℕ) :
    (∑ R ∈ Q.powersetCard (i+1), T.failures R) +
      (Q.powersetCard i \ T.legal).card * (Q.card - i) =
    (Q.powersetCard (i+1) \ T.legal).card * (i+1) := by
  have eq : (∑ R ∈ Q.powersetCard (i+1), T.failures R) =
      ∑ R ∈ Q.powersetCard (i+1) \ T.legal, T.failures R := by
    symm
    apply sum_subset sdiff_subset
    intro R hr hn
    have h : R ∈ T.legal := by by_contra he; exact hn (mem_sdiff.mpr ⟨hr,he⟩)
    simp [failures,h]
  rw [eq, ← T.pred_count, ← sum_add_distrib]
  refine (sum_congr rfl (g := fun _ => i+1) ?_).trans (by simp)
  intro R hr
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hr
  rw [failures, ite_eq_right hn, card_filter_add_card_filter_not, (mem_powersetCard.mp hm).2]

end TailData
end
end FranklWangUniform
