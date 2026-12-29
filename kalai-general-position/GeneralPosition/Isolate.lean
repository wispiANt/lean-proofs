module

public import GeneralPosition.Scores

@[expose] public section

open Finset
namespace Cascade
variable {α K E : Type} [DecidableEq α] [DecidableEq K]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {v : α → E} {U A : Finset α} {c : α → K}

open Classical in
def singles (D : Finset α) (c : α → K) :=
  D.filter fun x => ∀ y ∈ D, c y = c x → y = x

theorem mem_singles {D : Finset α} {x : α} :
    x ∈ singles D c ↔ x ∈ D ∧ ∀ y ∈ D, c y = c x → y = x := mem_filter

omit [FiniteDimensional ℝ E] in
theorem unique_choice {S : Finset α} {y : α → α} (hc : Circuit v A)

    (hex : ∀ D ⊆ S, D.Nonempty → ¬ Circuit v ((A \ D) ∪ D.image y))
    (hi : Set.InjOn c ↑A)
    (ho : ∀ x ∈ A, ∀ u ∈ U \ A, c u = c x → x ∈ S ∧ u = y x)
    {B : Finset α} (hb : B ⊆ U) (hB : Circuit v B)
    (hm : ∀ x ∈ A, ∃ u ∈ B, c u = c x) : B = A := by
  classical
  have hcard : B.card = A.card := hB.1.trans hc.1.symm
  by_contra hn
  let D := A \ B
  have hd : D.Nonempty := by
    by_contra! h
    have hsub : A ⊆ B := fun x hx => by
      by_contra hxb
      have : x ∈ D := mem_sdiff.mpr ⟨hx,hxb⟩
      simp [h] at this
    exact hn (eq_of_subset_of_card_le hsub hcard.le).symm
  have hrep (x) (hx : x ∈ D) : x ∈ S ∧ y x ∈ B := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    obtain ⟨u,hu,he⟩ := hm x ha
    have hout : u ∉ A := fun h => hn ((hi h ha he) ▸ hu)
    obtain ⟨hs,rfl⟩ := ho x ha u (mem_sdiff.mpr ⟨hb hu,hout⟩) he
    exact ⟨hs,hu⟩
  have hds : D ⊆ S := fun x hx => (hrep x hx).1
  have hin : (A \ D) ∪ D.image y ⊆ B := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · simp [D] at h; tauto
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (hrep z hz).2
  have hcover : A.image c ⊆ ((A \ D) ∪ D.image y).image c := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    by_cases h : x ∈ D
    · obtain ⟨u,hu,he⟩ := hm x hx
      have hout : u ∉ A := fun hh => (mem_sdiff.mp h).2 ((hi hh hx he) ▸ hu)
      have hey := (ho x hx u (mem_sdiff.mpr ⟨hb hu,hout⟩) he).2
      exact mem_image.mpr ⟨u,mem_union_right _ (mem_image.mpr ⟨x,h,hey.symm⟩),he⟩
    exact mem_image.mpr ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩),rfl⟩
  have heq := eq_of_subset_of_card_le hin (hcard.trans_le
    ((card_image_of_injOn hi).symm.trans_le ((card_le_card hcover).trans card_image_le)))
  exact hex D hds hd (heq.symm ▸ hB)

theorem UniformRow.isolate (h : UniformRow v U) (ha : A ⊆ U) (hc : Circuit v A)
    {t : α} (ht : t ∈ A) (hs : (A ∩ singles (U.erase t) c).Nonempty)
    (hz : A.card.choose 2 < (singles (U.erase t) c).card) :
    ∃ g : α → K, Set.InjOn g ↑A ∧ (∀ u ∉ A, g u = c u) ∧
      ∀ B ⊆ U, Circuit v B → (∀ x ∈ A, ∃ u ∈ B, g u = g x) → B = A := by
  classical
  let Z := singles (U.erase t) c
  let P := A ∩ Z
  let T := Z \ A
  have hp : P.card ≤ A.card := card_le_card inter_subset_left
  have ht' : t ∉ P := fun he => (mem_erase.mp
    (mem_singles.mp (mem_inter.mp he).2).1).1 rfl
  have hh := card_le_card (insert_subset ht (show P ⊆ A from inter_subset_left))
  rw [card_insert_of_notMem ht'] at hh
  have hpos : 0 < P.card := card_pos.mpr hs
  obtain ⟨S,hsa,hsc⟩ := exists_subset_card_eq (show A.card - P.card + 1 ≤ A.card by omega)
  have hspos : S.Nonempty := card_pos.mp (by omega)
  have hT : T ⊆ U \ A := by
    intro u hu
    obtain ⟨hz,hn⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨(mem_erase.mp (mem_singles.mp hz).1).2,hn⟩
  have hz' : T.card + P.card = Z.card := by
    rw [show P = Z ∩ A from inter_comm _ _]
    exact card_sdiff_add_card_inter _ _
  have hlt : S.card.choose 2 ≤ T.card := by
    change A.card.choose 2 < Z.card at hz
    have he : A.card = (S.card - 1) + (P.card - 1) + 1 := by omega
    have he' : S.card = (S.card - 1) + 1 := by omega
    rw [Nat.choose_two_right] at hz
    rw [Nat.choose_two_right]
    have hn : S.card * (S.card-1) + 2*(P.card-1) ≤ A.card * (A.card-1) := by
      have : S.card ≥ 2 := by omega
      have heq : A.card = S.card + (P.card-1) := by omega
      have heq' : A.card-1 = (S.card-1) + (P.card-1) := by omega
      rw [heq',heq]
      nlinarith
    omega
  obtain ⟨b,y,hb,hy,hyt,hex⟩ := h.substitutions ha hc hsa hspos hT hlt
  let D := S.erase b
  have hd : D ⊆ A := (erase_subset _ _).trans hsa
  have hcard : Fintype.card ↥(A \ D) ≤ Fintype.card ↥P := by
    rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset hd,
      show D.card = S.card-1 from card_erase_of_mem hb]
    omega
  let e := (Function.Embedding.nonempty_of_card_le hcard).some
  let w := fun x => if h : x ∈ A \ D then (e ⟨x,h⟩).val else y x
  have hw (x) (hx : x ∈ A) : w x ∈ Z ∧ (w x ∉ A → x ∈ D ∧ w x = y x) := by
    by_cases hd : x ∈ D
    · have he : w x = y x := by simp [w,hd]
      exact ⟨he.symm ▸ (mem_sdiff.mp (hyt x hd)).1,fun _ => ⟨hd,he⟩⟩
    have hp : w x ∈ P := by simpa only [w,dite_eq_left (mem_sdiff.mpr ⟨hx,hd⟩)] using
      (e ⟨x,mem_sdiff.mpr ⟨hx,hd⟩⟩).property
    exact ⟨(mem_inter.mp hp).2,fun h => (h (mem_inter.mp hp).1).elim⟩
  have hi : Set.InjOn w ↑A := by
    intro x hx z hz he
    unfold w at he
    split at he <;> split at he
    · exact congrArg Subtype.val (e.injective (Subtype.ext he))
    · rename_i hx' hz'
      exact ((mem_sdiff.mp (hyt z (by simp [show z ∈ A from hz] at hz'; exact hz'))).2
        (he ▸ (mem_inter.mp (e ⟨x,hx'⟩).property).1)).elim
    · rename_i hx' hz'
      exact ((mem_sdiff.mp (hyt x (by simp [show x ∈ A from hx] at hx'; exact hx'))).2
        (he.symm ▸ (mem_inter.mp (e ⟨z,hz'⟩).property).1)).elim
    · rename_i hx' hz'
      exact hy (by simp [show x ∈ A from hx] at hx'; exact hx')
        (by simp [show z ∈ A from hz] at hz'; exact hz') he
  let g := fun x => if x ∈ A then c (w x) else c x
  have hg : Set.InjOn g ↑A := by
    intro x hx z hz he
    have he' : c (w x) = c (w z) := by simpa [g,show x ∈ A from hx,show z ∈ A from hz] using he
    exact hi hx hz ((mem_singles.mp (hw z hz).1).2 _ (mem_singles.mp (hw x hx).1).1 he')
  refine ⟨g,hg,by intro u hu; simp [g,hu],fun B hb hB hm =>
    unique_choice hc hex hg ?_ hb hB hm⟩
  intro x hx u hu he
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  have he' := (mem_singles.mp (hw x hx).1).2 u
    (mem_erase.mpr ⟨fun he => hn (he.symm ▸ ht),hu⟩) (by simpa [g,hx,hn] using he)
  subst u
  exact (hw x hx).2 hn

end Cascade
