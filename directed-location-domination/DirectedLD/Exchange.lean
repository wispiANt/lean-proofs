module

public import DirectedLD.Optimal

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace DirectedLD
variable {V : Type*} [Fintype V] (L : V → Set V)

variable {D : Finset V} {z : V}

/-- Restricting new rows misses at most the row of the inserted vertex. -/
theorem cover :
    P L D ⊆ insert (tr L D z) ((P L (insert z D)).image (· ∩ D)) := by
  intro p hp
  rcases (mem_P L).mp hp with rfl | ⟨x,hx,rfl⟩
  · exact mem_insert_of_mem (mem_image.mpr ⟨∅,zeroP L,empty_inter _⟩)
  by_cases e : x = z
  · simp [e]
  exact mem_insert_of_mem (mem_image.mpr ⟨_,row L (show x ∉ insert z D by simp [e,hx]),
    restrict_tr L (subset_insert z D) x⟩)

theorem full_cover (hz : z ∈ R L D) :
    P L D ⊆ (P L (insert z D)).image (· ∩ D) := by
  intro p hp
  rcases mem_insert.mp (cover L (z := z) hp) with rfl | h
  · rcases (mem_Q L).mp ((mem_R L).mp hz).2 with e | ⟨x,hx,y,hy,ne,a,b⟩
    · exact mem_image.mpr ⟨∅,zeroP L,(empty_inter _).trans e.symm⟩
    by_cases xz : x = z
    · have yz : y ≠ z := xz ▸ ne.symm
      exact mem_image.mpr ⟨_,row L (show y ∉ insert z D by simp [yz,hy]),
        (restrict_tr L (subset_insert z D) y).trans b⟩
    exact mem_image.mpr ⟨_,row L (show x ∉ insert z D by simp [xz,hx]),
      (restrict_tr L (subset_insert z D) x).trans a⟩
  · exact h

theorem no_split (o : Optimal L D) (hz : z ∈ R L D) :
    Set.InjOn (fun p => p ∩ D) ↑(P L (insert z D)) := by
  intro a ha b hb e
  by_contra ne
  exact (o.first _ (o.src.trans (subset_insert z D))).not_gt
    (growth _ (full_cover L hz) ha hb ne e)

/-- A collision uses up the only possible loss. Removing either colliding
pattern leaves restriction injective, and the first score stays maximal. -/
theorem collision (o : Optimal L D) {a b : Finset V}
    (ha : a ∈ P L (insert z D)) (hb : b ∈ P L (insert z D))
    (ne : a ≠ b) (eq : a ∩ D = b ∩ D) :
    (P L D).card ≤ (P L (insert z D)).card ∧
    Set.InjOn (fun p => p ∩ D) ↑((P L (insert z D)).erase a) := by
  let U := P L (insert z D)
  let f := fun p : Finset V => p ∩ D
  have sub : U.image f ⊆ (U.erase a).image f := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    by_cases h : x = a
    · subst x
      exact mem_image.mpr ⟨b,mem_erase.mpr ⟨ne.symm,hb⟩,eq.symm⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨h,hx⟩)
  have l : (P L D).card ≤ (U.image f).card + 1 :=
    (card_le_card (cover L (z := z))).trans (card_insert_le _ _)
  have u : U.card ≤ (P L D).card := o.first _ (o.src.trans (subset_insert z D))
  have i := card_le_card sub
  have j : ((U.erase a).image f).card ≤ (U.erase a).card := card_image_le
  have e : (U.erase a).card + 1 = U.card := card_erase_add_one ha
  change (P L D).card ≤ U.card ∧ _
  exact ⟨by omega,injOn_of_card_image_eq (show ((U.erase a).image f).card =
    (U.erase a).card by omega)⟩

/-- Two repeated new patterns cannot collide. Other old repeated rows
retain both witnesses because restriction is injective off the collision. -/
theorem repeated_inj (o : Optimal L D) (hz : z ∈ X L D) :
    Set.InjOn (fun p => p ∩ D) ↑(Q L (insert z D)) := by
  intro a ha b hb eq
  by_contra ne
  obtain ⟨le,inj⟩ := collision L o (subQ L ha) (subQ L hb) ne eq
  have h : Q L D ⊆ (Q L (insert z D)).image (· ∩ D) := by
    intro p hp
    by_cases ep : a ∩ D = p
    · exact mem_image.mpr ⟨a,ha,ep⟩
    rcases (mem_Q L).mp hp with rfl | ⟨x,hx,y,hy,nxy,ex,ey⟩
    · exact mem_image.mpr ⟨∅,zeroQ L,empty_inter _⟩
    have aux (v : V) (hv : v ∉ D) (ev : tr L D v = p) :
        v ∉ insert z D ∧ tr L (insert z D) v ∩ D = p ∧
        tr L (insert z D) v ∈ (P L (insert z D)).erase a := by
      have nz : v ≠ z := by
        intro e
        subst v
        exact ((mem_X L).mp hz).2 (ev.symm ▸ hp)
      have out : v ∉ insert z D := by simp [nz,hv]
      have er := (restrict_tr L (subset_insert z D) v).trans ev
      exact ⟨out,er,mem_erase.mpr ⟨fun e => ep (e ▸ er),row L out⟩⟩
    obtain ⟨xo,xr,xm⟩ := aux x hx ex
    obtain ⟨yo,yr,ym⟩ := aux y hy ey
    exact mem_image.mpr ⟨_,(mem_Q L).mpr (.inr ⟨x,xo,y,yo,nxy,rfl,
      inj ym xm (yr.trans xr.symm)⟩),xr⟩
  exact (o.second _ (o.src.trans (subset_insert z D)) le).not_gt
    (growth _ h ha hb ne eq)

theorem drop_one (o : Optimal L D) (hz : z ∈ X L D) :
    (∃ a : Finset V, a ∉ Q L (insert z D) ∧
      Set.InjOn (fun p => p ∩ D) ↑((P L (insert z D)).erase a)) ∨
    Set.InjOn (fun p => p ∩ D) ↑(P L (insert z D)) := by
  by_cases h : Set.InjOn (fun p => p ∩ D) ↑(P L (insert z D))
  · exact .inr h
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨a,ha,b,hb,e,ne⟩ := h
  by_cases q : a ∈ Q L (insert z D)
  · exact .inl ⟨b,fun r => ne (repeated_inj L o hz q r e),
      (collision L o hb ha ne.symm e.symm).2⟩
  exact .inl ⟨a,q,(collision L o ha hb ne e).2⟩
end DirectedLD
