module

public import FranklWangUniform.Exchanges
public import FranklWangUniform.Shifts

@[expose] public section

namespace FranklWangUniform.Shifts
open Finset
variable {n i a : ℕ} {W E D A B : Finset (Fin n)} {x y : Fin n} {H : Family n}

structure Axis (H : Family n) (x y : Fin n) (W : Finset (Fin n)) (i a : ℕ) : Prop where
  hx : x ∈ W
  hy : y ∉ W
  size : W.card = 2+3*i
  room : a+1 ≤ Wᶜ.card
  limit : (Wᶜ.erase y).card ≤ 3*a
  union : ThreeUnion H
  model : compress x y H = (layer n (i+(a+1))).filter fun X => (X ∩ W).card ≤ i

namespace Axis
variable (s : Axis H x y W i a)
include s

theorem fresh (he : E ∈ (W.erase x).powersetCard i) (hd : D ∈ (W.erase x).powersetCard i) :
    ∃ G ∈ (W.erase x).powersetCard i, Disjoint E G ∧ Disjoint D G := by
  obtain ⟨G,hg,cg⟩ := exists_subset_card_eq (show i ≤ (W.erase x \ (E ∪ D)).card by
    rw [card_sdiff_of_subset (union_subset (mem_powersetCard.mp he).1 (mem_powersetCard.mp hd).1),
      card_erase_of_mem s.hx,s.size]
    have := card_union_le E D
    rw [(mem_powersetCard.mp he).2,(mem_powersetCard.mp hd).2] at this
    omega)
  exact ⟨G,mem_powersetCard.mpr ⟨hg.trans sdiff_subset,cg⟩,
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hg h')).2 (mem_union_left _ h),
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hg h')).2 (mem_union_right _ h)⟩

theorem present {Z : Finset (Fin n)} (he : E ∈ (W.erase x).powersetCard i)
    (hz : Z ∈ Wᶜ.powersetCard (a+1)) : E ∪ Z ∈ compress x y H := by
  obtain ⟨se,ce⟩ := mem_powersetCard.mp he
  obtain ⟨sz,cz⟩ := mem_powersetCard.mp hz
  have sw := se.trans (erase_subset _ _)
  have dis : Disjoint E Z := disjoint_left.mpr fun _ h h' => mem_compl.mp (sz h') (sw h)
  rw [s.model,mem_filter,mem_layer,card_union_of_disjoint dis,ce,cz]
  have e : (E ∪ Z) ∩ W = E := by
    ext j
    simp only [mem_inter,mem_union]
    constructor
    · exact fun h => h.1.resolve_right fun hj => mem_compl.mp (sz hj) h.2
    exact fun h => ⟨.inl h,sw h⟩
  rw [e,ce]
  exact ⟨rfl,le_rfl⟩

theorem choice (he : E ∈ (W.erase x).powersetCard i) (ha : A ∈ (Wᶜ.erase y).powersetCard a) :
    insert y (E ∪ A) ∈ H ∨ insert x (E ∪ A) ∈ H := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  have hn : y ∉ A := fun h => notMem_erase _ _ (sa h)
  have hy : y ∉ E := fun h => s.hy (mem_of_mem_erase ((mem_powersetCard.mp he).1 h))
  have hx : x ∉ E ∪ A := by
    intro h
    rcases mem_union.mp h with h|h
    · exact notMem_erase _ _ ((mem_powersetCard.mp he).1 h)
    exact mem_compl.mp (mem_of_mem_erase (sa h)) s.hx
  have h := s.present he (Z := insert y A) (mem_powersetCard.mpr ⟨insert_subset
    (mem_compl.mpr s.hy) (sa.trans (erase_subset _ _)),by rw [card_insert_of_notMem hn,ca]⟩)
  rw [union_insert] at h
  have e := (compress_mem.mp h).1
  have ne : x ≠ y := fun h => s.hy (h ▸ s.hx)
  have hs : sw x y (insert y (E ∪ A)) = insert x (E ∪ A) := by
    have h' := sw_eq (y := y) (mem_insert_self x (E ∪ A)) (by simp [ne.symm,hy,hn])
    rw [erase_insert hx] at h'
    rw [← h',sw_sw]
  rwa [hs] at e

theorem compatible (he : E ∈ (W.erase x).powersetCard i)
    (hd : D ∈ (W.erase x).powersetCard i) (hdis : Disjoint E D)
    (hu : (Wᶜ.erase y \ (A ∪ B)).card ≤ a+1)
    (hx : insert x (E ∪ A) ∈ H) (hy : insert y (D ∪ B) ∈ H) : False := by
  obtain ⟨G,hg,deg,ddg⟩ := s.fresh he hd
  obtain ⟨Z,hz,sz,cz⟩ := exists_subsuperset_card_eq
    (show Wᶜ.erase y \ (A ∪ B) ⊆ Wᶜ from sdiff_subset.trans (erase_subset _ _)) hu s.room
  have h := s.present hg (Z := Z) (mem_powersetCard.mpr ⟨sz,cz⟩)
  obtain ⟨C,hc,cover⟩ : ∃ C ∈ H, ∀ j ∈ G ∪ Z, j ≠ x → j ≠ y → j ∈ C := by
    rcases (compress_mem.mp h).1 with h|h
    · exact ⟨_,h,fun _ hj _ _ => hj⟩
    exact ⟨_,h,fun j hj hn hn' => by simpa [Equiv.swap_apply_of_ne_of_ne hn hn'] using hj⟩
  have sub : insert x (E ∪ D ∪ G) ∪ Wᶜ ⊆ insert x (E ∪ A) ∪ insert y (D ∪ B) ∪ C := by
    intro j hj
    by_cases ex : j = x
    · subst j; simp
    by_cases ey : j = y
    · subst j; simp
    by_cases t : j ∈ A ∪ B
    · simp only [mem_union,mem_insert] at t ⊢; tauto
    rcases mem_union.mp hj with hj|hj
    · rcases mem_union.mp ((mem_insert.mp hj).resolve_left ex) with hj|hj
      · simp only [mem_union,mem_insert] at hj ⊢; tauto
      exact mem_union_right _ (cover j (mem_union_left _ hj) ex ey)
    exact mem_union_right _ (cover j (mem_union_right _ (hz (mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨ey,hj⟩,t⟩))) ex ey)
  have hu' := (card_le_card sub).trans (s.union _ hx _ hy _ hc)
  have r := union_subset (union_subset (mem_powersetCard.mp he).1 (mem_powersetCard.mp hd).1)
    (mem_powersetCard.mp hg).1
  have dis : Disjoint (insert x (E ∪ D ∪ G)) Wᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (insert_subset s.hx (r.trans (erase_subset _ _)) h)
  rw [card_union_of_disjoint dis,card_insert_of_notMem (fun h => notMem_erase _ _ (r h)),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨deg,ddg⟩),card_union_of_disjoint hdis,
    (mem_powersetCard.mp he).2,(mem_powersetCard.mp hd).2,(mem_powersetCard.mp hg).2,
    card_compl,Fintype.card_fin,s.size] at hu'
  have hle := card_le_univ W
  rw [Fintype.card_fin,s.size] at hle
  omega

theorem transfer (he : E ∈ (W.erase x).powersetCard i)
    (hd : D ∈ (W.erase x).powersetCard i)
    (ha : A ∈ (Wᶜ.erase y).powersetCard a) (hb : B ∈ (Wᶜ.erase y).powersetCard a)
    (hn : (A ∪ B).card ≤ a+1) (hx : insert x (E ∪ A) ∈ H) :
    insert y (D ∪ B) ∉ H := by
  obtain ⟨G,hg,deg,ddg⟩ := s.fresh he hd
  obtain ⟨C,hc,u,v⟩ := bridge_tail s.limit ha hb hn
  have h := (s.choice hg hc).resolve_left (s.compatible he hg deg u hx)
  rw [union_comm] at v
  exact s.compatible hg hd ddg.symm v h

theorem propagate (he : E ∈ (W.erase x).powersetCard i)
    (hd : D ∈ (W.erase x).powersetCard i)
    (ha : A ∈ (Wᶜ.erase y).powersetCard a) (hb : B ∈ (Wᶜ.erase y).powersetCard a)
    (hx : insert x (E ∪ A) ∈ H) : insert y (D ∪ B) ∉ H := by
  have h : insert x (E ∪ B) ∈ H := by
    apply connected_layer (fun X => insert x (E ∪ X) ∈ H) ha hb hx
    intro X hX Y hY hn h
    exact (s.choice he hY).resolve_left (s.transfer he he hX hY hn h)
  exact s.transfer he hd hb hb (by rw [union_idempotent,(mem_powersetCard.mp hb).2]; omega) h

end Axis
end FranklWangUniform.Shifts
