module

public import AlonThree.DescentBoard

@[expose] public section

/-! # Attaining a partial graph after promotion

Keep all the old witness vertices and realize the requested message in
each chosen sender block. For the remaining slots take the union of the
old forbidden sites and all marks from active senders. -/

namespace AlonThree.Descent
open Finset Rise

variable {C V Z R : Type} {D s L loss x k : ℕ} [Fintype V]
    {G : SimpleGraph V} (B : Block V G s L loss)
    (F : Frame Z (C × Fin D) V) (col : Z → Fin 3)
    (proper : ∀ ⦃z w⦄, F.exterior.Adj z w → col z ≠ col w)
    (contact : ∀ z p v, F.contact z p v → col z ≠ B.color v)
    (senders : Finset C) (marks : C → Space Z C V D → Prop)
    {active : R → C → Prop} (T : Tester C R active D loss x)
local notation "A" => board B F col senders marks proper contact
local notation "F₀" => frame B F col proper contact senders marks T

private theorem contact_cases {u : Space Z C V D} {p : Slot senders D} {v : V}
    (h : (A).graph B T |>.Adj u (.inr (atSlot p v))) :
    (∃ z, u = .inl z ∧ F.contact z p.val v) ∨
      ∃ c d w, u = .inr (c,d,w) ∧ B.mark w = some 0 ∧ marks c (.inr (atSlot p v)) := by
  rcases h with h | ⟨_,h|h⟩
  · cases u with
    | inl z => exact .inl ⟨z,rfl,h⟩
    | inr a =>
      have eq : a.1 = p.val.1 := h.2.1
      exact (p.property (eq ▸ h.1)).elim
  · rcases h with ⟨_,_,⟨a,d,j,⟨hs,w,eq,_⟩,_⟩⟩ | ⟨c,d,⟨_,w,eq,hw⟩,hm⟩
    · have e : (a,d,w) = atSlot p v := Sum.inr.inj eq
      exact (p.property (show (atSlot p v).1 ∈ senders from (congrArg Prod.fst e) ▸ hs)).elim
    · exact .inr ⟨c,d,w,eq.symm,hw,hm⟩
  · exact (no_conflict B F col proper contact senders marks T p v u h).elim

variable [DecidableEq C] [Fintype C] [DecidableEq V]

private theorem promote_count (J : Finset (C × Fin D × V)) (S : Finset (C × Fin D))
    (cards : ∀ c d, (part J c d).card =
      if (c,d) ∈ S ∧ c ∈ senders then s else 0)
    (all : ∀ u ∈ J, u.1 ∈ senders) :
    (J.subtype fun z => z.1 ∈ senders).card +
      s * (S.subtype fun p => p.1 ∉ senders).card = s * S.card := by
  have count : J.card = s * (S.filter fun p => p.1 ∈ senders).card := by
    rw [card_eq_sum_part]
    have eq : (∑ c, ∑ d, (part J c d).card) =
        ∑ p : C × Fin D, if p ∈ S ∧ p.1 ∈ senders then s else 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => cards c d
    rw [eq,← sum_filter,sum_const,smul_eq_mul,mul_comm]
    congr 2
    ext p
    simp
  rw [card_subtype,filter_eq_self.mpr all,card_subtype,count,← mul_add,
    card_filter_add_card_filter_not]

/-- Attainment for a schedule whose local witnesses avoid the enlarged
physical losses. The allowance doubles only on the still unopened slots. -/
theorem promote_success [DecidableEq Z] (r : R) (E : Finset (Outside Z senders D V))
    (lost : Finset (Slot senders D)) (Zbad : Finset Z) (Pbad : Finset (C × Fin D))
    (suc : F.Success s L k Zbad Pbad)
    (hz : ∀ z ∉ Zbad, Sum.inl z ∉ E ∧ ∀ a, active r a → ¬ marks a (.inl z))
    (hslot : ∀ p ∈ lost, p.val ∈ Pbad)
    (good : ∀ c (hc : c ∈ senders) d, (c,d) ∉ Pbad → ¬ B.bad
      (univ.filter fun v => Sum.inr (⟨(c,d,v),hc⟩ : Outer senders D V) ∈ E))
    (light : ∀ c d, (c,d) ∉ Pbad → ∃ N : Finset V, N.card ≤ L ∧
      ∀ a, active r a → ∀ v, marks a (.inr (c,d,v)) → v ∈ N) :
    (F₀).Success s (2*L) k E lost := by
  classical
  obtain ⟨I,S,old,hi,hzbad,hpbad,hsize,hold⟩ := suc
  have clean (z : Z) (h : z ∈ I) := hz z (disjoint_left.mp hzbad h)
  have cover (p : C × Fin D) : ∃ N : Finset V, p ∈ S →
      N.card ≤ 2*L ∧ (∀ z ∈ I, ∀ v, F.contact z p v → v ∈ N) ∧
      ∀ a, active r a → ∀ v, marks a (.inr (p.1,p.2,v)) → v ∈ N := by
    by_cases hp : p ∈ S
    · obtain ⟨size,hit⟩ := hold p hp
      obtain ⟨N,small,hN⟩ := light p.1 p.2 (disjoint_left.mp hpbad hp)
      exact ⟨old p ∪ N,fun _ => ⟨(card_union_le _ _).trans (by omega),
        fun z h v e => mem_union_left _ (hit z h v e),
        fun a ha v e => mem_union_right _ (hN a ha v e)⟩⟩
    exact ⟨∅,fun h => (hp h).elim⟩
  choose N hN using cover
  obtain ⟨req,star,honest⟩ := (A).honest B T r
  have chooseSet (c : C) (d : Fin D) : ∃ W : Finset V, G.IsIndepSet W ∧
      W.card = (if (c,d) ∈ S ∧ c ∈ senders then s else 0) ∧
      ∀ v ∈ W, (c,d) ∈ S ∧ c ∈ senders ∧ v ∉ N (c,d) ∧
        (B.mark v = none ∨ B.mark v = some (req c d)) ∧
        ∀ hc : c ∈ senders, Sum.inr (⟨(c,d,v),hc⟩ : Outer senders D V) ∉ E := by
    by_cases h : (c,d) ∈ S ∧ c ∈ senders
    · obtain ⟨W,hW,free,avoid,msg⟩ := B.select _
        (good c h.2 d (disjoint_left.mp hpbad h.1)) _ (hN _ h.1).1 (req c d)
      refine ⟨W,hW.isIndepSet,by simpa [h] using hW.card_eq,?_⟩
      intro v hv
      exact ⟨h.1,h.2,disjoint_left.mp avoid hv,msg v hv,fun _ e =>
        disjoint_left.mp free hv (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
    exact ⟨∅,by simp,by simp [h],by simp⟩
  choose W hw using chooseSet
  let J := univ.filter fun u : C × Fin D × V => u.2.2 ∈ W u.1 u.2.1
  have mem (c : C) (d : Fin D) (v : V) : (c,d,v) ∈ J ↔ v ∈ W c d := by simp [J]
  have desc (c : C) (d : Fin D) (v : V) (h : (c,d,v) ∈ J) :=
    (hw c d).2.2 v ((mem c d v).mp h)
  have cross (z : Z) (hz : z ∈ I) (c : C) (d : Fin D) (v : V)
      (h : (c,d,v) ∈ J) : ¬ F.contact z (c,d) v := by
    obtain ⟨hp,_,no,_⟩ := desc c d v h
    exact fun e => no ((hN _ hp).2.1 z hz v e)
  have independent : ((A).graph B T).IsIndepSet (I.disjSum J) := by
    apply honest
    · rintro (z|⟨c,d,v⟩) h (y|⟨a,b,w⟩) g ne edge <;>
        simp only [mem_coe,inl_mem_disjSum,inr_mem_disjSum] at h g
      · exact hi h g (fun e => ne (by rw [e])) edge
      · exact cross z h a b w g edge
      · exact cross y g c d v h edge
      · obtain ⟨_,rfl,rfl,adj⟩ := edge
        exact (hw c d).1 ((mem _ _ _).mp h) ((mem _ _ _).mp g) adj.ne adj
    · rintro a ha (z|⟨c,d,v⟩) h
      · exact (clean z (inl_mem_disjSum.mp h)).2 a ha
      obtain ⟨hp,_,no,_⟩ := desc c d v (inr_mem_disjSum.mp h)
      exact fun e => no ((hN _ hp).2.2 a ha v e)
    · intro c _ d v hv
      exact (desc c d v (inr_mem_disjSum.mp hv)).2.2.2.1
  let J' := J.subtype fun u => u.1 ∈ senders
  have maps (u : Outside Z senders D V) (hu : u ∈ I.disjSum J') :
      incl senders u ∈ I.disjSum J := by
    rcases u with z|y
    · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp hu)
    exact inr_mem_disjSum.mpr (mem_subtype.mp (inr_mem_disjSum.mp hu))
  refine ⟨I.disjSum J',S.subtype (fun p => p.1 ∉ senders),fun p => N p.val,
    ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro u hu v hv _ edge
    have adj : ((A).graph B T).Adj (incl senders u) (incl senders v) := edge
    exact independent (maps u hu) (maps v hv) adj.ne adj
  · rintro (z|⟨⟨c,d,v⟩,hc⟩) h
    · exact (clean z (inl_mem_disjSum.mp h)).1
    exact (desc c d v (mem_subtype.mp (inr_mem_disjSum.mp h))).2.2.2.2 hc
  · exact fun p hp h => disjoint_left.mp hpbad (mem_subtype.mp hp) (hslot p h)
  · have cards (c : C) (d : Fin D) : part J c d = W c d := by
      ext v
      exact mem_part.trans (mem c d v)
    have total := promote_count senders J S (s := s)
      (fun c d => by rw [cards]; exact (hw c d).2.1)
      (fun u h => (desc _ _ _ h).2.1)
    rw [card_disjSum,add_assoc,← hsize]
    exact congrArg (I.card + ·) total
  · intro p hp
    obtain ⟨small,oldHits,sent⟩ := hN p.val (mem_subtype.mp hp)
    refine ⟨small,?_⟩
    intro u hu v edge
    have hm := maps u hu
    rcases contact_cases B F col proper contact senders marks T
      (u := incl senders u) (p := p) (v := v) edge with ⟨z,eq,h⟩ | ⟨c,d,w,eq,hw',h⟩
    · rw [eq] at hm
      exact oldHits z (inl_mem_disjSum.mp hm) v h
    · rw [eq] at hm
      have msg := (desc c d w (inr_mem_disjSum.mp hm)).2.2.2.1
      rw [hw'] at msg
      exact sent c ((star c d).mp (by simpa [eq_comm] using msg)) v h

end AlonThree.Descent
