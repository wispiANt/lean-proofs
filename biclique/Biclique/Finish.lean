module
public import Biclique.Accounting
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
variable {B : Type} [Fintype B] {r s M n d : ℕ} {X Y : Family B}

/-- Full rows can save at most one touch per shared board. If their boards miss
a right word, Hall supplies extra touches unless that word equals the heavy set. -/
theorem hard (h : Loom X Y r s n d) (hd : 0 < d) (hn : 10*d ≤ n)
    (sp : Spread X s) (hs : 1 ≤ s) (hr : 100*s^2 ≤ r) (hm : 100*r^2 ≤ M)
    (S : Finset (Cell B r s M)) (ht : LeftTest X S) (hg : RightTest Y S) :
    2*(r*s*M)-1 ≤ S.card := by
  by_contra! bad
  obtain ⟨hl,hg'⟩ := tight h hd hn sp ht hg hs hr hm bad
  let D := dense S
  let H := heavy S
  let V := boards D
  let F := onSet (rows S) H
  have hh : H.card = s := hl.1
  have vv : V.card = r := hg'.2.1
  have yf : Y H := h.left.minimum _ hl.2.1 hh.le
  have inj : Set.InjOn (board : Row B r M → B) ↑D :=
    card_image_iff.mp (vv.trans hg'.1.symm)
  have overlap : (F ∩ D).card ≤ (V ∩ H).card := by
    apply card_le_card_of_injOn board
    · intro w hw
      obtain ⟨wf,wd⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨mem_image_of_mem _ wd,(mem_filter.mp wf).2⟩
    · exact inj.mono (by intro w hw; exact (mem_inter.mp hw).2)
  have total : (rows S \ D).card + r*s*M ≤ S.card := by
    have b := cost_bound S D
    rw [show progression_mass S D = r*s*M from dense_full hg'] at b
    have := card_sdiff_add_card_inter (rows S) D
    omega
  have f : r*s*M ≤ F.card := heavy_full hl
  have diff := card_sdiff_add_card_inter F D
  have sub : F \ D ⊆ rows S \ D := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have := card_le_card sub
  have big : 1 < (V ∩ H).card := by omega
  by_cases hit : Hits Y V
  · have xv := h.right.minimum V hit vv.le
    obtain ⟨v,_,uv⟩ := h.cross _ _ xv yf
    have le : V ∩ H ⊆ {v} := fun w hw => mem_singleton.mpr (uv w (mem_inter.mp hw))
    exact (not_le.mpr big) (by simpa using card_le_card le)
  unfold Hits at hit
  push Not at hit
  obtain ⟨y,hy,dy⟩ := hit
  have yy := h.right.size y hy
  have miss : ∃ v ∈ y, v ∉ H := by
    by_contra! no
    have eq := eq_of_subset_of_card_le (show y ⊆ H from fun _ => no _) (by omega)
    subst y
    have e : V ∩ H = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr dy).symm
    rw [e,card_empty] at big; omega
  obtain ⟨v,vy,vh⟩ := miss
  have noD (w) (hw : w ∈ dense S) (wy : w.1.1 ∈ y) : False :=
    dy _ wy (mem_image_of_mem board hw)
  have hb : S.card ≤ 2*r*s*M := by rw [← mul_assoc,← mul_assoc] at bad; omega
  obtain ⟨i,hi⟩ := right_hall hg hb hs hr hm hy yy (by
    have e : ((dense S).filter fun w => w.1.1 ∈ y) = ∅ :=
      eq_empty_of_forall_notMem (fun w hw => noD w (mem_filter.mp hw).1 (mem_filter.mp hw).2)
    simp [e]) (fun w hw wy => (noD w hw wy).elim) v vy
  let J := onSet (rows S) {v}
  have j : M-4*r ≤ J.card := by
    have le := progression_row_count S {v} (M-4*r) (by
      intro u hu; rw [mem_singleton.mp hu]
      exact (show M-4*r ≤ (touched S v i).card by omega).trans
        (single_le_sum (f := fun j => (touched S v j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)))
    simpa [J] using le
  have dis : Disjoint (F \ D) J := by
    rw [disjoint_left]
    intro w hw hj
    exact vh ((mem_singleton.mp (mem_filter.mp hj).2) ▸ (mem_filter.mp (mem_sdiff.mp hw).1).2)
  have both : (F \ D) ∪ J ⊆ rows S \ D := by
    apply union_subset sub
    intro w hw
    obtain ⟨wt,we⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨wt,fun wd => noD w wd (by change board w ∈ y; rwa [mem_singleton.mp we])⟩
  have g := card_le_card both
  rw [card_union_of_disjoint dis] at g
  have lim : (V ∩ H).card ≤ s := (card_le_card inter_subset_right).trans_eq hh
  have rs : 100*s ≤ r := by nlinarith only [hs,hr]
  have : 4*r+s ≤ M := by nlinarith only [hs,rs,hm]
  omega
end Biclique
