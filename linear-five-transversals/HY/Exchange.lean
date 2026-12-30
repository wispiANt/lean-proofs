module

public import HY.Double

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V T U A B e : Finset α}
  {E : Finset (Finset α)} {x y z : α}

open Classical in
noncomputable def incoming (E : Finset (Finset α)) (T : Finset α) (z : α) : Finset α :=
  T.filter fun x => ∃ A, Light E T x A ∧ z ∈ A

def Marked (E : Finset (Finset α)) (T e : Finset α) : Prop :=
  ∃ x y A B z, Double T e x y ∧ Light E T x A ∧ Light E T y B ∧ z ∈ A ∧ z ∈ B

theorem mem_incoming : x ∈ incoming E T z ↔ ∃ A, Light E T x A ∧ z ∈ A := by
  classical
  unfold incoming
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨_,ha,_⟩ := h; exact ha.1,h⟩⟩

theorem Light.unique (a : Light E T x A) (b : Light E T x B) : A = B := by
  by_contra ne
  obtain ⟨u,hu,hA⟩ := b.2.2.2.2 _ (mem_erase.mpr ⟨ne,a.2.1⟩)
  exact (mem_erase.mp hu).1 (a.2.2.2.1 u (mem_erase.mp hu).2 hA)

theorem Light.outside (a : Light E T x A) (za : z ∈ A) (ne : z ≠ x) : z ∉ T :=
  fun zt => ne (a.2.2.2.1 _ zt za)

/-- In a swap at a marked double the other endpoint gets the old double
as its only private edge. -/
theorem light_exchange (l : Linear E)
    (a : Light E T x A) (b : Light E T y B) (za : z ∈ A) (zb : z ∈ B)
    (zx : z ≠ x) (he : e ∈ E) (d : Double T e x y) :
    Light E (insert z (T.erase x)) y e := by
  have yx := d.2.2.1.symm
  have ze : z ∉ e := by
    intro hz
    have eq := common_edge_unique l he a.2.1 zx hz za d.1 a.2.2.1
    exact yx (a.2.2.2.1 y b.1 (eq ▸ d.2.1))
  refine ⟨mem_insert_of_mem (mem_erase.mpr ⟨yx,b.1⟩),he,d.2.1,?_,?_⟩
  · intro u hu ue
    rcases mem_insert.mp hu with rfl|ut
    · exact (ze ue).elim
    obtain ⟨ux,hu'⟩ := mem_erase.mp ut
    exact (d.2.2.2.2.2 u hu' ue).resolve_left ux
  · intro f hf
    obtain ⟨fe,fh⟩ := mem_erase.mp hf
    by_cases zf : z ∈ f
    · have zy : z ≠ y := fun eq => a.outside za zx (eq.symm ▸ b.1)
      exact ⟨z,mem_erase.mpr ⟨zy,mem_insert_self _ _⟩,zf⟩
    have fa : f ≠ A := fun eq => zf (eq.symm ▸ za)
    have fb : f ≠ B := fun eq => zf (eq.symm ▸ zb)
    obtain ⟨v,hv,vf⟩ := a.2.2.2.2 _ (mem_erase.mpr ⟨fa,fh⟩)
    by_cases vy : v = y
    · obtain ⟨u,hu,uf⟩ := b.2.2.2.2 _ (mem_erase.mpr ⟨fb,fh⟩)
      have ux : u ≠ x := by
        intro ux
        exact fe (common_edge_unique l fh he yx (vy ▸ vf) d.2.1 (ux ▸ uf) d.1)
      exact ⟨u,mem_erase.mpr ⟨(mem_erase.mp hu).1,
        mem_insert_of_mem (mem_erase.mpr ⟨ux,(mem_erase.mp hu).2⟩)⟩,uf⟩
    exact ⟨v,mem_erase.mpr ⟨vy,mem_insert_of_mem hv⟩,vf⟩

theorem incoming_subset (h : Five V E) (l : Linear E) (t : Minimum V E T)
    (a : Light E T x A) (za : z ∈ A) (zx : z ≠ x) :
    (incoming E T z).erase x ⊆ (incoming E (insert z (T.erase x)) x).erase z := by
  intro y hy
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  obtain ⟨B,b,zb⟩ := mem_incoming.mp hy
  obtain ⟨e,⟨he,d⟩,_⟩ := forced_double h l t a b yx.symm za zb
  exact mem_erase.mpr ⟨fun eq => a.outside za zx (eq ▸ b.1),
    mem_incoming.mpr ⟨e,light_exchange l a b za zb zx he d,d.1⟩⟩

theorem h_reverse (h : Five V E) (l : Linear E) (t : Minimum V E T)
    (a : Light E T x A) (za : z ∈ A) (zx : z ≠ x) :
    (incoming E T z).card = (incoming E (insert z (T.erase x)) x).card := by
  obtain ⟨t',a',back⟩ := swap h t a za zx
  have fwd := incoming_subset h l t a za zx
  have rev := incoming_subset h l t' a' a.2.2.1 zx.symm
  rw [back] at rev
  have eq := Subset.antisymm fwd rev
  have hc := card_erase_add_one (mem_incoming.mpr ⟨A,a,za⟩)
  rw [eq,card_erase_add_one (mem_incoming.mpr ⟨A,a',a.2.2.1⟩)] at hc
  exact hc.symm

end HenningYeo
