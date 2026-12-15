module

public import DirectedLD.Optimal

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace DirectedLD
variable {V : Type*} [Fintype V] (L : V → Set V)

/- Adapted from the Foucaud–Henning locating-total domination proof. -/
/-- Restrict a family to as many coordinates as the number of patterns
minus one. The prescribed coordinates already separate their singletons. -/
theorem project_family (S P₀ : Finset V) (F : Finset (Finset V))
    (sub : P₀ ⊆ S) (bounded : ∀ T ∈ F, T ⊆ S) (zero : ∅ ∈ F)
    (sing : ∀ b ∈ P₀, {b} ∈ F) :
    ∃ L : Finset V, P₀ ⊆ L ∧ L ⊆ S ∧ L.card + 1 ≤ F.card ∧
      Set.InjOn (fun T => T ∩ L) (F : Set (Finset V)) := by
  let im := fun L : Finset V => F.image (fun T => T ∩ L)
  let ok := fun L : Finset V => P₀ ⊆ L ∧ L ⊆ S ∧ L.card + 1 ≤ (im L).card
  have start : ok P₀ := by
    refine ⟨Subset.rfl, sub, ?_⟩
    let f := fun x : V => ({x} : Finset V)
    have h : insert ∅ (P₀.image f) ⊆ im P₀ := by
      intro T hT
      rcases mem_insert.mp hT with rfl | hT
      · exact mem_image.mpr ⟨∅, zero, by simp⟩
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hT
      exact mem_image.mpr ⟨{b}, sing b hb, inter_eq_left.mpr (singleton_subset_iff.mpr hb)⟩
    have e : ∅ ∉ P₀.image f := by simp [f]
    have hi : Function.Injective f := by intro x y; simp [f]
    simpa only [card_insert_of_notMem e, card_image_of_injective _ hi] using card_le_card h
  obtain ⟨L, hL, mx⟩ := exists_max_image (univ.filter ok) card
    ⟨P₀, mem_filter.mpr ⟨mem_univ _, start⟩⟩
  obtain ⟨p, l, n⟩ := (mem_filter.mp hL).2
  refine ⟨L, p, l, n.trans card_image_le, ?_⟩
  intro A ha B hb same
  change A ∩ L = B ∩ L at same
  by_contra ne
  have diff : ∃ z ∈ S, ¬(z ∈ A ↔ z ∈ B) := by
    by_contra! h
    exact ne (Finset.ext fun z => ⟨fun hz => (h z (bounded A ha hz)).mp hz,
      fun hz => (h z (bounded B hb hz)).mpr hz⟩)
  obtain ⟨z, hz, dz⟩ := diff
  have nz : z ∉ L := by
    intro h
    apply dz
    simpa [h] using (show z ∈ A ∩ L ↔ z ∈ B ∩ L from same ▸ Iff.rfl)
  let U := insert z L
  have le : L ⊆ U := subset_insert _ _
  have cut (T : Finset V) : T ∩ U ∩ L = T ∩ L := by
    rw [inter_assoc, inter_eq_right.mpr le]
  have cover : im L ⊆ (im U).image (fun T => T ∩ L) := by
    intro T h
    obtain ⟨C,hc,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨C ∩ U, mem_image_of_mem _ hc, cut C⟩
  have neq : A ∩ U ≠ B ∩ U := by
    intro e
    apply dz
    simpa [U] using (show z ∈ A ∩ U ↔ z ∈ B ∩ U from e ▸ Iff.rfl)
  have g := growth (fun T => T ∩ L) cover
    (show A ∩ U ∈ im U from mem_image_of_mem _ ha)
    (show B ∩ U ∈ im U from mem_image_of_mem _ hb) neq (by rw [cut, cut, same])
  have cu : U.card = L.card + 1 := card_insert_of_notMem nz
  have h := mx U (mem_filter.mpr ⟨mem_univ _, p.trans le, insert_subset hz l, by omega⟩)
  omega

/-- Project with no prescribed columns, then restore all sources. -/
theorem columns {D : Finset V} (opt : Optimal L D) :
    (D \ sources L).card + 1 ≤ (P L D).card := by
  have bd : ∀ p ∈ P L D, p ⊆ D := by
    intro p hp
    rcases (mem_P L).mp hp with rfl | ⟨x,_,rfl⟩
    · exact empty_subset _
    · exact filter_subset _ _
  obtain ⟨C,_,cd,sz,inj⟩ := project_family D ∅ (P L D) (empty_subset _) bd
    (zeroP L) (by simp)
  let B := C ∪ sources L
  have sb : sources L ⊆ B := subset_union_right
  have cb : C ⊆ B := subset_union_left
  have bd' : B ⊆ D := union_subset cd opt.src
  let f := fun p : Finset V => p ∩ B
  have fi : Set.InjOn f ↑(P L D) := by
    intro a ha b hb e
    apply inj ha hb
    change a ∩ B = b ∩ B at e
    simpa only [inter_assoc,inter_eq_right.mpr cb] using
      congrArg (fun p => p ∩ C) e
  have cp : (P L D).image f ⊆ P L B := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rcases (mem_P L).mp hq with rfl | ⟨x,hx,rfl⟩
    · simpa [f] using (zeroP (D := B) L)
    · exact (mem_P L).mpr (.inr ⟨x,mt (@bd' x) hx,(restrict_tr L bd' x).symm⟩)
  have cq : (Q L D).image f ⊆ Q L B := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rcases (mem_Q L).mp hq with rfl | ⟨x,hx,y,hy,ne,rfl,e⟩
    · simpa [f] using (zeroQ (D := B) L)
    · exact (mem_Q L).mpr (.inr ⟨x,fun h => hx (bd' h),y,fun h => hy (bd' h),
        ne,(restrict_tr L bd' x).symm,by unfold f; rw [← e,restrict_tr L bd']⟩)
  have a := card_le_card cp
  have b := card_le_card cq
  rw [card_image_of_injOn fi] at a
  rw [card_image_of_injOn (show Set.InjOn f ↑(Q L D) from
    fun _ h _ g => fi (subQ L h) (subQ L g))] at b
  have r : B \ sources L ⊆ C := by
    intro v hv
    exact (mem_union.mp (mem_sdiff.mp hv).1).resolve_right (mem_sdiff.mp hv).2
  exact (Nat.add_le_add_right ((opt.last B sb a b).trans (card_le_card r)) 1).trans sz
end DirectedLD
