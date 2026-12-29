module

public import GeneralPosition.Systems

@[expose] public section

open Finset Classical
namespace Cascade.Failure
noncomputable section
variable {d r k : ℕ} {f : Failure d r k} {J : Finset (Fin r)}
  {Y S I P T A B : Finset (Point d)} {i : Fin r} {c : ℕ}

structure Receiver (f : Failure d r k) (J : Finset (Fin r))
    (Y S : Finset (Point d)) (i : Fin r) (c : ℕ) where
  row : Row f.X f.x S
  member : i ∈ J
  ground : Y ⊆ f.X
  sub : S ⊆ Y
  floor : f.Floor J Y c

namespace Receiver
variable (W : f.Receiver J Y S i c)

def Ready (P : Finset (Point d)) :=
  P ⊆ Y \ S ∧ ∃ L, f.Lists (J.erase i) (Y \ (S ∪ P)) L

def State (P : Finset (Point d)) (p : Point d → ℝ) :=
  Ready (f := f) (J := J) (Y := Y) (S := S) (i := i) P ∧
  W.row.Prices P p ∧ ∃ A ⊆ P, ∃ E : W.row.Change A, E.Tight p

def pins (P : Finset (Point d)) (p : Point d → ℝ) :=
  S.filter fun u => W.row.Pinned P p u

def values (P : Finset (Point d)) (p : Point d → ℝ) :=
  Cascade.excess (W.row.profile f.X) (W.pins P p)

variable {W} {p : Point d → ℝ} {y : Point d}

theorem ready_change (hr : Ready (f := f) (J := J) (Y := Y) (S := S) (i := i) P)
    (ha : A ⊆ P) (E : W.row.Change A) : c+1 ≤ E.drop.card := by
  obtain ⟨hp,L,hl⟩ := hr
  have hs : E.endpoint ⊆ S ∪ P := subset_union_right.trans
    (E.union ▸ union_subset_union Subset.rfl ha : S ∪ E.endpoint ⊆ S ∪ P)
  rw [E.drop_size]
  exact Nat.succ_le_succ (W.floor.at_row W.member hl
    (hs.trans (union_subset W.sub (hp.trans sdiff_subset)))
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (hs h')) sdiff_subset E.valid)

theorem two_changes (hr : Ready (f := f) (J := J) (Y := Y) (S := S) (i := i) P)
    (ha : A ⊆ P) (hb : B ⊆ P) (E : W.row.Change A) (F : W.row.Change B)
    (hn : A ≠ B) (he : y ∈ E.drop) (hf : y ∈ F.drop) : y ∈ f.strict J Y := by
  obtain ⟨hp,L,hl⟩ := hr
  have hs : E.endpoint ∪ F.endpoint ⊆ S ∪ P := by
    apply union_subset
    · apply (subset_union_right (s₁ := S)).trans
      rw [E.union]
      exact union_subset_union Subset.rfl ha
    apply (subset_union_right (s₁ := S)).trans
    rw [F.union]
    exact union_subset_union Subset.rfl hb
  have hh : E.endpoint ≠ F.endpoint := by
    intro h
    exact hn (by rw [← E.outside,← F.outside,h])
  have hy := E.inside he
  rw [← E.diff] at he
  rw [← F.diff] at hf
  exact strict_of_two hl E.valid F.valid hh
    (hs.trans (union_subset W.sub (hp.trans sdiff_subset)))
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (hs h')) sdiff_subset
    W.ground (W.sub hy) (fun h => (mem_sdiff.mp h).2 (mem_union_left _ hy))
    (fun h => (mem_union.mp h).elim (mem_sdiff.mp he).2 (mem_sdiff.mp hf).2)

theorem State.input (h : W.State P p) : ∃ A ⊆ P, Row.Input f.x S A := by
  obtain ⟨A,ha,E,_⟩ := h.2.2
  exact ⟨A,ha,E.input⟩

theorem State.bounds (h : W.State P p) :
    c ≤ W.values P p ∧ W.values P p + c ≤ transverse f.X f.x := by
  obtain ⟨A,ha,E,ht⟩ := h.2.2
  have hsub : E.drop ⊆ W.pins P p := fun u hu =>
    mem_filter.mpr ⟨E.inside hu,A,ha,E,ht,hu⟩
  have hc := ready_change (W := W) h.1 ha E
  constructor
  · apply le_trans _ (excess_mono _ hsub)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < E.drop.card by omega)
    have he : E.drop.image (W.row.profile f.X) ⊆ {W.row.profile f.X z} :=
      image_subset_iff.mpr fun _ hy => mem_singleton.mpr (E.tied hy hz)
    have hl := card_le_card he
    rw [card_singleton] at hl
    unfold Cascade.excess
    omega
  have hs : c ≤ rowRank (S : Set (Point d)) := by
    obtain ⟨_,L,hL⟩ := h.1
    exact W.floor.at_row W.member hL W.sub
      (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_union_left _ h'))
      sdiff_subset W.row.supp
  exact (Nat.add_le_add (excess_mono _ (show W.pins P p ⊆ S from filter_subset _ _)) hs).trans
    (W.row.profile_excess W.row.supp W.row.sub)

def candidates (f : Failure d r k) (J : Finset (Fin r)) (Y S : Finset (Point d))
    (i : Fin r) (P : Finset (Point d)) := f.strict (J.erase i) (Y \ (S ∪ P))

theorem State.test (h : W.State P p) (hy : y ∈ candidates f J Y S i P) :
    ∃ q, W.State (insert y P) q ∧ (∀ z ∈ P, q z = p z) ∧
      ∃ B ⊆ insert y P, y ∈ B ∧ ∃ F : W.row.Change B, F.Tight q := by
  obtain ⟨hy,L,hL⟩ := mem_filter.mp hy
  obtain ⟨hy,hout⟩ := mem_sdiff.mp hy
  obtain ⟨hs,hp⟩ := not_or.mp (mt mem_union.mpr hout)
  obtain ⟨A,ha,hc⟩ := h.input
  obtain ⟨q,hq,he,B,hB,hyB,F,hF⟩ := h.2.1.append ha hc
    (mem_sdiff.mpr ⟨W.ground hy,hs⟩) hp
  have hh : Y \ (S ∪ insert y P) = (Y \ (S ∪ P)).erase y := by
    ext; simp; tauto
  exact ⟨q,⟨⟨insert_subset (mem_sdiff.mpr ⟨hy,hs⟩) h.1.1,L,hh.symm ▸ hL⟩,
    hq,B,hB,F,hF⟩,he,B,hB,hyB,F,hF⟩

theorem State.old_release (_h : W.State P p) {q : Point d → ℝ}
    (hy : y ∉ P) (hq : W.State (insert y P) q)
    (hb : B ⊆ insert y P) (hyB : y ∈ B) (F : W.row.Change B) :
    F.drop ∩ W.pins P p ⊆ f.strict J Y := by
  intro z hz
  obtain ⟨hf,hz⟩ := mem_inter.mp hz
  obtain ⟨A,ha,E,_,he⟩ := (mem_filter.mp hz).2
  exact two_changes (W := W) hq.1 (ha.trans (subset_insert _ _)) hb E F
    (fun he => hy (ha (he.symm ▸ hyB))) he hf

theorem start (W : f.Receiver J Y S i c) (he : Edge f.X f.x I S) (hi : I ⊆ Y)
    {L} (hl : f.Lists (J.erase i) (Y \ I) L) : ∃ p, W.State (I \ S) p := by
  have hs := sdiff_subset_sdiff (hi.trans W.ground) (Subset.rfl (s := S))
  obtain ⟨E⟩ := W.row.change_exists hs (he.anchor f.gp)
  obtain ⟨p,hp,ht⟩ := E.start
  have hh : S ∪ (I \ S) = I := by rw [union_comm,sdiff_union_of_subset he.subset]
  exact ⟨p,⟨sdiff_subset_sdiff hi Subset.rfl,L,by rwa [hh]⟩,hp,_,Subset.rfl,E,ht⟩

end Receiver
end
end Cascade.Failure
