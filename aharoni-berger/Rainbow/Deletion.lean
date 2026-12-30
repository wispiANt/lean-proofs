module
public import Rainbow.Bridge

@[expose] public section
namespace Rainbow
open Classical Finset
variable {I X Y : Type} {E : Board I X Y} {R : Finset I} {P : Finset X}
  {A : Set (Picks I X Y)} {D : Finset Y}

noncomputable def trim (E : Board I X Y) (D : Finset Y) : Board I X Y :=
  fun i => (E i).filter fun b => b.2 ∉ D

def Avoid (D : Finset Y) (T : Picks I X Y) : Prop :=
  ∀ e ∈ T, e.2.2 ∉ D

def Stable (E : Board I X Y) (R : Finset I) (P : Finset X) (A : Set (Picks I X Y)) : Prop :=
  ∀ T ∈ A, Valid E R T ∧ T.image (fun e => e.2.1) = P ∧
    ∀ i ∈ R, i ∉ T.image Prod.fst → ∀ b ∈ E i, b.2 ∉ T.image (fun e => e.2.2) →
      b.1 ∈ P ∧ insert (i,b) (T.filter (fun e => e.2.1 ≠ b.1)) ∈ A

theorem trim_rows {m L : ℕ} (hr : Rows E R m)
    (loss : ∀ i ∈ R, ((E i).filter fun b => b.2 ∈ D).card ≤ L) :
    Rows (trim E D) R (m-L) := by
  intro i hi
  have sub : (trim E D i : Set (X × Y)) ⊆ E i := filter_subset _ _
  refine ⟨?_, ((hr i hi).2.1.mono sub), ((hr i hi).2.2.mono sub)⟩
  have h := card_filter_add_card_filter_not (s := E i) (fun b => b.2 ∈ D)
  have hl := loss i hi
  have hm := (hr i hi).1
  unfold trim
  omega

theorem stable_trim (ha : Stable E R P A) :
    Stable (trim E D) R P {T | T ∈ A ∧ Avoid D T} := by
  intro T hT
  obtain ⟨ht,hd⟩ := hT
  obtain ⟨hv,hp,hm⟩ := ha T ht
  refine ⟨⟨fun e he => ⟨(hv.1 e he).1, mem_filter.mpr ⟨(hv.1 e he).2,hd e he⟩⟩,
    hv.2⟩,hp,?_⟩
  intro i hi hn b hb hy
  obtain ⟨he,hb'⟩ := mem_filter.mp hb
  obtain ⟨hx,hu⟩ := hm i hi hn b he hy
  refine ⟨hx,hu,?_⟩
  intro e he'
  rcases mem_insert.mp he' with rfl | hf
  · exact hb'
  · exact hd _ (mem_filter.mp hf).1

theorem restart (ha : Stable E R P A) {T : Picks I X Y} (ht : T ∈ A) (hd : Avoid D T) :
    Closed (trim E D) R P :=
  ⟨{U | U ∈ A ∧ Avoid D U},⟨T, ht,hd⟩,stable_trim ha⟩

def Hit (E : Board I X Y) (P : Finset X) (D : Finset Y) (i : I) : Prop :=
  ∃ b ∈ E i, b.1 ∉ P ∧ b.2 ∈ D

theorem forced (ha : Stable E R P A) {T : Picks I X Y} (ht : T ∈ A) (hd : Avoid D T)
    {i : I} (hi : i ∈ R) (hh : Hit E P D i) : i ∈ T.image Prod.fst := by
  obtain ⟨b,hb,hx,hy⟩ := hh
  by_contra hn
  apply hx
  apply ((ha T ht).2.2 i hi hn b hb ?_).1
  intro h
  obtain ⟨e,he,eq⟩ := mem_image.mp h
  exact hd e he (eq.symm ▸ hy)

theorem frozen (ha : Stable E R P A) {T : Picks I X Y} (ht : T ∈ A) (hd : Avoid D T)
    {e : I × X × Y} (he : e ∈ T) (hh : Hit E P D e.1)
    {i : I} (hi : i ∈ R) (hn : i ∉ T.image Prod.fst)
    {b : X × Y} (hb : b ∈ trim E D i) (hy : b.2 ∉ T.image (fun a => a.2.2)) :
    e.2.1 ≠ b.1 := by
  have hs := stable_trim (D := D) ha T ⟨ht,hd⟩
  obtain ⟨hu,hv⟩ := (hs.2.2 i hi hn b hb hy).2
  have ht' := (ha T ht).1
  have h := forced ha hu hv (ht'.1 e he).1 hh
  obtain ⟨a,ha',eq⟩ := mem_image.mp h
  rcases mem_insert.mp ha' with rfl | hf
  · exact False.elim (hn (mem_image.mpr ⟨e,he,eq.symm⟩))
  · obtain ⟨hat,hx⟩ := mem_filter.mp hf
    exact (ht'.2.1 hat he eq) ▸ hx

end Rainbow
