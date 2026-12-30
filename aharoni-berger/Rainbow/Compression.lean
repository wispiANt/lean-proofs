module
public import Rainbow.Deletion

@[expose] public section
namespace Rainbow
open Classical Finset
variable {I X Y : Type} {E : Board I X Y} {R B : Finset I} {P : Finset X}
  {A : Set (Picks I X Y)} {e : I × X × Y}

def Present (B : Finset I) (A : Set (Picks I X Y)) : Prop :=
  ∀ T ∈ A, B ⊆ T.image Prod.fst

def Reduce (e : I × X × Y) (A : Set (Picks I X Y)) : Set (Picks I X Y) :=
  {U | e ∉ U ∧ insert e U ∈ A}

theorem reduce_present (hb : Present B A) : Present (B.erase e.1) (Reduce e A) := by
  intro U hu i hi
  have h := hb (insert e U) hu.2 (mem_erase.mp hi).2
  rw [image_insert] at h
  exact (mem_insert.mp h).resolve_left (mem_erase.mp hi).1

theorem reduce_stable (ha : Stable E R P A) (hb : Present B A) (he : e.1 ∈ B) :
    Stable (trim E {e.2.2}) (R.erase e.1) (P.erase e.2.1) (Reduce e A) := by
  intro U hu
  obtain ⟨hne,hu'⟩ := hu
  obtain ⟨hv,hp,hm⟩ := ha _ hu'
  have sub : (U : Set (I × X × Y)) ⊆ ↑(insert e U : Picks I X Y) :=
    fun _ h => mem_insert_of_mem h
  have avoid : ∀ {Z : Type} (f : I × X × Y → Z),
      Set.InjOn f (↑(insert e U : Picks I X Y)) → f e ∉ U.image f := by
    intro Z f hf h
    obtain ⟨a,ha',eq⟩ := mem_image.mp h
    exact hne ((hf (sub ha') (mem_insert_self _ _) eq) ▸ ha')
  have hc := avoid _ hv.2.1
  have hx := avoid _ hv.2.2.1
  have hy := avoid _ hv.2.2.2
  refine ⟨⟨?_, hv.2.1.mono sub, hv.2.2.1.mono sub, hv.2.2.2.mono sub⟩,?_,?_⟩
  · intro a hat
    have h := hv.1 a (sub hat)
    refine ⟨mem_erase.mpr ⟨fun eq => hc (mem_image.mpr ⟨a,hat,eq⟩),h.1⟩,
      mem_filter.mpr ⟨h.2,fun eq => hy (mem_image.mpr ⟨a,hat,mem_singleton.mp eq⟩)⟩⟩
  · rw [← hp,image_insert,erase_insert hx]
  · intro i hi hn b hbe hby
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    obtain ⟨hbi,hby'⟩ := mem_filter.mp hbe
    have miss : i ∉ (insert e U).image Prod.fst := by
      rw [image_insert]
      exact fun h => hn ((mem_insert.mp h).resolve_left hne')
    have free : b.2 ∉ (insert e U).image (fun a => a.2.2) := by
      rw [image_insert]
      exact fun h => hby ((mem_insert.mp h).resolve_left (fun eq => hby' (mem_singleton.mpr eq)))
    obtain ⟨hbp,hs⟩ := hm i hi' miss b hbi free
    rw [filter_insert] at hs
    have diff : e.2.1 ≠ b.1 := by
      by_contra eq
      rw [ite_eq_right (not_not.mpr eq)] at hs
      have h := hb _ hs he
      rw [image_insert] at h
      exact hc (image_mono _ (filter_subset _ _) ((mem_insert.mp h).resolve_left (Ne.symm hne')))
    rw [ite_eq_left diff,insert_comm] at hs
    refine ⟨mem_erase.mpr ⟨Ne.symm diff,hbp⟩,?_,hs⟩
    intro h
    rcases mem_insert.mp h with eq | hf
    · exact hne' (congrArg Prod.fst eq.symm)
    · exact hne (mem_filter.mp hf).1

theorem trim_one {t : ℕ} (hr : Rows E R t) (y : Y) : Rows (trim E {y}) R (t-1) := by
  apply trim_rows hr
  intro i hi
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨ha',hay⟩ := mem_filter.mp ha
  obtain ⟨hb',hby⟩ := mem_filter.mp hb
  exact (hr i hi).2.2 ha' hb' ((mem_singleton.mp hay).trans (mem_singleton.mp hby).symm)

theorem compress [Fintype X] [Fintype Y] {d k : ℕ} (hk : Lower d k)
    (hc : R.card = P.card + 1) (hr : Rows E R (P.card+d))
    (ha : Stable E R P A) (ne : A.Nonempty) (hb : Present B A) :
    B.card + k ≤ P.card := by
  induction B using Finset.induction_on generalizing E R P A with
  | empty => simpa using hk.2 E R P hc hr ⟨A,ne,ha⟩
  | @insert i B hi ih =>
    obtain ⟨T,ht⟩ := ne
    obtain ⟨e,het,eq⟩ := mem_image.mp (hb T ht (mem_insert_self i B))
    subst i
    have ha' := reduce_stable ha hb (mem_insert_self e.1 B)
    have hb' := reduce_present (e := e) hb
    rw [erase_insert hi] at hb'
    have ne' : (Reduce e A).Nonempty :=
      ⟨T.erase e, notMem_erase _ _, by rw [insert_erase het]; exact ht⟩
    have hp : e.2.1 ∈ P := by
      rw [← (ha T ht).2.1]
      exact mem_image_of_mem _ het
    have hri := ((ha T ht).1.1 e het).1
    have hp' := card_erase_of_mem hp
    have hr' := card_erase_of_mem hri
    have pos := card_pos.mpr (show P.Nonempty from ⟨_,hp⟩)
    have hm : Rows (trim E {e.2.2}) (R.erase e.1) ((P.erase e.2.1).card + d) := by
      rw [show (P.erase e.2.1).card + d = P.card+d-1 by omega]
      exact fun j hj => trim_one hr _ j (mem_erase.mp hj).2
    have small := ih (by omega) hm ha' ne' hb'
    rw [card_insert_of_notMem hi]
    omega

theorem deletion_bound [Fintype X] [Fintype Y] {d L k : ℕ} {D : Finset Y}
    (hk : Lower (d-L) k) (hc : R.card = P.card + 1) (hr : Rows E R (P.card+d))
    (ha : Stable E R P A) {T : Picks I X Y} (ht : T ∈ A) (hd : Avoid D T)
    (hl : L ≤ d) (loss : ∀ i ∈ R, ((E i).filter fun b => b.2 ∈ D).card ≤ L) :
    (R.filter (Hit E P D)).card + k ≤ P.card := by
  have h := trim_rows hr loss
  rw [show P.card+d-L = P.card+(d-L) by omega] at h
  apply compress hk hc h (stable_trim ha) ⟨T,ht,hd⟩
  intro U hu i hi
  exact forced ha hu.1 hu.2 (mem_filter.mp hi).1 (mem_filter.mp hi).2

theorem free_symbol [Fintype X] [Fintype Y] {d : ℕ} (hk : Lower d P.card)
    (hc : R.card = P.card + 1) (hr : Rows E R (P.card+d))
    (ha : Stable E R P A) (ne : A.Nonempty) (y : Y) :
    ∃ T ∈ A, Avoid {y} T := by
  by_contra bad
  have used : ∀ U ∈ A, y ∈ U.image (fun a => a.2.2) := by
    intro U hu
    by_contra h
    exact bad ⟨U,hu,fun a hat hy => h (mem_image.mpr ⟨a,hat,mem_singleton.mp hy⟩)⟩
  obtain ⟨T,ht⟩ := ne
  obtain ⟨e,he,rfl⟩ := mem_image.mp (used T ht)
  let C := {U | U ∈ A ∧ e ∈ U}
  have stable : Stable E R P C := by
    intro U hu
    obtain ⟨hu',heu⟩ := hu
    obtain ⟨hv,hp,hm⟩ := ha U hu'
    refine ⟨hv,hp,?_⟩
    intro i hi hn b hb hy
    obtain ⟨hx,hs⟩ := hm i hi hn b hb hy
    refine ⟨hx,hs,?_⟩
    obtain ⟨a,hat,eq⟩ := mem_image.mp (used _ hs)
    rcases mem_insert.mp hat with rfl | hf
    · exact False.elim (hy (mem_image.mpr ⟨e,heu,eq.symm⟩))
    · have hae := hv.2.2.2 (mem_filter.mp hf).1 heu eq
      exact mem_insert_of_mem (hae ▸ hf)
  have pres : Present {e.1} C := by
    intro U hu
    exact singleton_subset_iff.mpr (mem_image_of_mem Prod.fst hu.2)
  have impossible := compress hk hc hr stable ⟨T,ht,he⟩ pres
  simp at impossible

theorem singleton_bound [Fintype X] [Fintype Y] {d k : ℕ} (hd : 1 ≤ d)
    (hk : Lower d P.card) (hk' : Lower (d-1) k)
    (hc : R.card = P.card + 1) (hr : Rows E R (P.card+d))
    (h : Closed E R P) (y : Y) :
    (R.filter (Hit E P {y})).card + k ≤ P.card := by
  obtain ⟨A,ne,ha⟩ := h
  obtain ⟨T,ht,hy⟩ := free_symbol hk hc hr ha ne y
  apply deletion_bound hk' hc hr ha ht hy hd
  intro i hi
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨ha',hay⟩ := mem_filter.mp ha
  obtain ⟨hb',hby⟩ := mem_filter.mp hb
  exact (hr i hi).2.2 ha' hb' ((mem_singleton.mp hay).trans (mem_singleton.mp hby).symm)

end Rainbow
