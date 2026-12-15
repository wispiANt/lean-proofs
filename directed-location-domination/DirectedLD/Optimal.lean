module

public import DirectedLD.Basic

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace DirectedLD
variable {V : Type*} [Fintype V] (L : V → Set V)

structure Optimal (D : Finset V) : Prop where
  src : sources L ⊆ D
  first : ∀ E, sources L ⊆ E → (P L E).card ≤ (P L D).card
  second : ∀ E, sources L ⊆ E → (P L D).card ≤ (P L E).card →
    (Q L E).card ≤ (Q L D).card
  last : ∀ E, sources L ⊆ E → (P L D).card ≤ (P L E).card →
    (Q L D).card ≤ (Q L E).card → (D \ sources L).card ≤ (E \ sources L).card

theorem optimal_exists : ∃ D, Optimal L D := by
  let A := univ.filter fun D : Finset V => sources L ⊆ D
  obtain ⟨a,ha,ma⟩ := exists_max_image A (fun D => (P L D).card)
    ⟨sources L,mem_filter.mpr ⟨mem_univ _,Subset.rfl⟩⟩
  let B := A.filter fun D => (P L a).card ≤ (P L D).card
  obtain ⟨b,hb,mb⟩ := exists_max_image B (fun D => (Q L D).card)
    ⟨a,mem_filter.mpr ⟨ha,le_rfl⟩⟩
  let C := B.filter fun D => (Q L b).card ≤ (Q L D).card
  obtain ⟨d,hd,md⟩ := exists_min_image C (fun D => (D \ sources L).card)
    ⟨b,mem_filter.mpr ⟨hb,le_rfl⟩⟩
  obtain ⟨hdB,hq⟩ := mem_filter.mp hd
  obtain ⟨hdA,hp⟩ := mem_filter.mp hdB
  have adm (E) (h : sources L ⊆ E) : E ∈ A := mem_filter.mpr ⟨mem_univ _,h⟩
  have good (E) (h : sources L ⊆ E) (e : (P L d).card ≤ (P L E).card) : E ∈ B :=
    mem_filter.mpr ⟨adm E h,hp.trans e⟩
  exact ⟨d,(mem_filter.mp hdA).2,fun E h => (ma E (adm E h)).trans hp,
    fun E h e => (mb E (good E h e)).trans hq,
    fun E h e f => md E (mem_filter.mpr ⟨good E h e,hq.trans f⟩)⟩
end DirectedLD
