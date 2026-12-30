module
public import Rainbow.Explicit

@[expose] public section
namespace Rainbow
open Classical Finset
variable {I X Y : Type} {E : Board I X Y} {R : Finset I} {P : Finset X}
  {A : Set (Picks I X Y)}

theorem permanent [Fintype X] [Fintype Y] {d k : ℕ} (hk : Lower d k)
    (hc : R.card = P.card + 1) (hr : Rows E R (P.card+d))
    (ha : Stable E R P A) (ne : A.Nonempty) (Z : Finset Y)
    (hz : ∀ T ∈ A, Z ⊆ T.image (fun e => e.2.2)) :
    Z.card + k ≤ P.card := by
  obtain ⟨T,ht⟩ := ne
  let V := T.filter fun e => e.2.2 ∈ Z
  let C := {U | U ∈ A ∧ V ⊆ U}
  have st : Stable E R P C := by
    intro U hu
    obtain ⟨hu',sub⟩ := hu
    obtain ⟨hv,hp,hm⟩ := ha U hu'
    refine ⟨hv,hp,?_⟩
    intro i hi hn b hb hy
    obtain ⟨hx,hs⟩ := hm i hi hn b hb hy
    refine ⟨hx,hs,?_⟩
    intro e he
    obtain ⟨a,hat,eq⟩ := mem_image.mp (hz _ hs (mem_filter.mp he).2)
    rcases mem_insert.mp hat with rfl | hf
    · exact False.elim (hy (mem_image.mpr ⟨e,sub he,eq.symm⟩))
    · have hae := hv.2.2.2 (mem_filter.mp hf).1 (sub he) eq
      exact mem_insert_of_mem (hae ▸ hf)
  have pres : Present (V.image Prod.fst) C := fun _ hu => image_mono _ hu.2
  have count := compress hk hc hr st ⟨T,ht,filter_subset _ _⟩ pres
  have sub : (V : Set (I × X × Y)) ⊆ T := filter_subset _ _
  rw [card_image_iff.mpr ((ha T ht).1.2.1.mono sub)] at count
  have sle : Z ⊆ V.image (fun e => e.2.2) := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hz T ht hy)
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hy⟩,rfl⟩
  exact le_trans (Nat.add_le_add_right ((card_le_card sle).trans card_image_le) _) count

/-- Only track a specified set of targets in each row when budgeting losses. -/
theorem tracked_rows (F : I → Finset Y) {d L : ℕ} (hl : L ≤ d)
    (hr : Rows E R (P.card+d)) (hf : ∀ i ∈ R, F i ⊆ (E i).image Prod.snd)
    (cf : ∀ i ∈ R, (F i).card = P.card+d) (D : Finset Y)
    (loss : ∀ i ∈ R, (D ∩ F i).card ≤ L) : Rows (trim E D) R (P.card+(d-L)) := by
  intro i hi
  have sub : (trim E D i : Set (X × Y)) ⊆ E i := filter_subset _ _
  refine ⟨?_,(hr i hi).2.1.mono sub,(hr i hi).2.2.mono sub⟩
  have s : F i \ D ⊆ (trim E D i).image Prod.snd := by
    intro y hy
    obtain ⟨hfy,hn⟩ := mem_sdiff.mp hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hf i hi hfy)
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hn⟩,rfl⟩
  have eq := card_sdiff_add_card_inter (F i) D
  rw [inter_comm,cf i hi] at eq
  have := loss i hi
  exact le_trans (by omega) ((card_le_card s).trans card_image_le)

theorem outside_size {d : ℕ} (hr : Rows E R (P.card+d)) (i : I) (hi : i ∈ R) :
    d ≤ (outside E P i).card := by
  obtain ⟨hm,hx,hy⟩ := hr i hi
  have gx : ((E i).filter fun b => b.1 ∈ P).card ≤ P.card :=
    card_le_card_of_injOn Prod.fst (fun _ hb => (mem_filter.mp hb).2)
      (hx.mono (fun _ hb => (mem_filter.mp hb).1))
  have gy : (outside E P i).card = ((E i).filter fun b => b.1 ∉ P).card :=
    card_image_iff.mpr (hy.mono (fun _ hb => (mem_filter.mp hb).1))
  have gc := card_filter_add_card_filter_not (s := E i) (fun b => b.1 ∈ P)
  omega

end Rainbow
