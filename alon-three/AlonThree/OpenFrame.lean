module

public import AlonThree.Frame
public import AlonThree.RiseFrame
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Opening the remaining slots

A physical site in an outer slot is either a new exterior vertex or
a site of an inner slot. Contacts with the former become exterior edges.
The cap uses arbitrary sets of inner coordinates, whereas attainment
reserves all inner slots touched by the outer witness.
-/

namespace AlonThree.Frame

open Finset

variable {X Y P Q V W : Type}
    (F : Frame X P W) (G : Frame Y Q V) (e : Site Y Q V ≃ W)

/-- The part of the outer frame touching newly promoted vertices. -/
def promote (F : Frame X P W) (e : Site Y Q V ≃ W) : Frame X P Y where
  exterior := F.exterior
  contact x p y := F.contact x p (e (.inl y))

/-- Open every slot, keeping all old contacts at their physical addresses. -/
def openSlots : Frame (Site X P Y) (P × Q) V where
  exterior := (F.promote e).fill G.exterior
  contact
    | .inl x, (p,q), v => F.contact x p (e (.inr ⟨q,v⟩))
    | .inr z, (p,q), v => z.1 = p ∧ G.contact z.2 q v

/-- The color on a newly promoted vertex is inherited from the inner frame. -/
def openColor (cx : X → Fin 3) (cy : Y → Fin 3) : Site X P Y → Fin 3 :=
  Sum.elim cx (fun z => cy z.2)

theorem open_proper (cx : X → Fin 3) (cy : Y → Fin 3) (cv : V → Fin 3) (cw : W → Fin 3)
    (fx : ∀ ⦃x y⦄, F.exterior.Adj x y → cx x ≠ cx y)
    (ft : ∀ x p w, F.contact x p w → cx x ≠ cw w)
    (gy : ∀ ⦃x y⦄, G.exterior.Adj x y → cy x ≠ cy y)
    (gt : ∀ y q v, G.contact y q v → cy y ≠ cv v)
    (ey : ∀ y, cw (e (.inl y)) = cy y)
    (ev : ∀ q v, cw (e (.inr ⟨q,v⟩)) = cv v) :
    (∀ ⦃x y⦄, (F.openSlots G e).exterior.Adj x y →
      openColor cx cy x ≠ openColor cx cy y) ∧
    (∀ x p v, (F.openSlots G e).contact x p v → openColor cx cy x ≠ cv v) := by
  constructor
  · rintro (x|⟨p,y⟩) (a|⟨q,b⟩) h
    · exact fx h
    · exact (ft x q _ h).trans_eq (ey b)
    · exact ((ft a p _ h).trans_eq (ey y)).symm
    · exact gy h.2
  · rintro (x|⟨p,y⟩) ⟨a,q⟩ v h
    · exact (ft x a _ h).trans_eq (ev q v)
    · exact gt y q v h.2

variable [Fintype X] [Fintype P] [Fintype Y] [Fintype Q]
    {s k t L M : ℕ}

/-- The inner cap gives an admissible outer slot set, with no need
to prove its independence in a filled block. -/
theorem open_cap (hf : F.Cap t k) (hg : G.Cap s t) :
    (F.openSlots G e).Cap s k := by
  classical
  intro J U hj hu hc
  let I := univ.filter fun x => Sum.inl x ∈ J
  let B := fun p => univ.filter fun y => Sum.inr ⟨p,y⟩ ∈ J
  have eq : J = pack I B := by
    ext z
    rcases z with (x|⟨p,y⟩) <;> simp [pack,I,B]
  rw [eq] at hj hc ⊢
  obtain ⟨hi,hb,ht⟩ := ((F.promote e).pack_indep (G := G.exterior) I B).mp hj
  let A := fun p => (pack (B p) (fun q => U (p,q))).map e.toEmbedding
  have small (p : P) : (A p).card ≤ t := by
    unfold A
    rw [card_map,pack_card]
    refine hg (B p) (fun q => U (p,q)) (hb p) (fun q => hu (p,q)) ?_
    intro y hy q v hv h
    exact hc (.inr ⟨p,y⟩) (by simp [pack,hy]) (p,q) v hv ⟨rfl,h⟩
  have avoid : ∀ x ∈ I, ∀ p, ∀ w ∈ A p, ¬ F.contact x p w := by
    intro x hx p w hw
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
    rcases z with y|⟨q,v⟩
    · exact ht x hx p y (inl_mem_disjSum.mp hz)
    · exact hc (.inl x) (by simp [pack,hx]) (p,q) v (by simpa [pack] using hz)
  have bound := hf I A hi small avoid
  simp only [A,card_map,pack_card,sum_add_distrib] at bound
  rwa [pack_card,Fintype.sum_prod_type,add_assoc]

/-- An available copy of the inner frame survives its physical losses and
any M extra sites. If a reserved site lies in an inner slot, the whole slot
is removed. Both loss lists may be enlarged. -/
def Reserved (G : Frame Y Q V) (e : Site Y Q V ≃ W) (s L t M : ℕ)
    (E : Finset (Site X P Y)) (D : Finset (P × Q)) (p : P) : Prop :=
  ∀ A : Finset W, A.card ≤ M → ∃ (Ey : Finset Y) (Dq : Finset Q),
    G.Success s L t Ey Dq ∧
    (∀ y, Sum.inr ⟨p,y⟩ ∈ E ∨ e (.inl y) ∈ A → y ∈ Ey) ∧
    ∀ q, (p,q) ∈ D ∨ (∃ v, e (.inr ⟨q,v⟩) ∈ A) → q ∈ Dq

omit [Fintype X] [Fintype Y] in
private theorem slot_count [DecidableEq Q] (R : P → Finset Q) :
    (univ.filter fun z : P × Q => z.2 ∈ R z.1).card = ∑ p, (R p).card := by
  rw [← card_sigma]
  apply card_bij (fun z _ => (⟨z.1,z.2⟩ : Σ _ : P, Q))
  · exact fun z h => mem_sigma.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · exact fun z _ w _ h => congrArg (fun x : Σ _ : P, Q => (x.1,x.2)) h
  · rintro ⟨p,q⟩ h
    exact ⟨(p,q),mem_filter.mpr ⟨mem_univ _,(mem_sigma.mp h).2⟩,rfl⟩

omit [Fintype X] [Fintype Y] in
/-- Use an outer success with contact allowance M (twice the reserve of
the raised block in the descent). Inner reservation removes all old contacts
into selected slots, leaving just their original allowance L. -/
theorem open_success {E : Finset (Site X P Y)} {D : Finset (P × Q)}
    {Ex : Finset X} {lost : Finset P}
    (outer : F.Success t M k Ex lost) (he : ∀ x, Sum.inl x ∈ E → x ∈ Ex)
    (inner : ∀ p ∉ lost, G.Reserved e s L t M E D p) :
    (F.openSlots G e).Success s L k E D := by
  classical
  obtain ⟨I,S,A,hi,hiE,hs,sz,ha⟩ := outer
  have choices (p : P) : ∃ (J : Finset Y) (R : Finset Q) (B : Q → Finset V),
      G.exterior.IsIndepSet J ∧
      J.card + s * R.card = (if p ∈ S then t else 0) ∧
      (∀ y ∈ J, Sum.inr ⟨p,y⟩ ∉ E ∧ ∀ x ∈ I, ¬ F.contact x p (e (.inl y))) ∧
      ∀ q ∈ R, (p,q) ∉ D ∧ (B q).card ≤ L ∧
        (∀ x ∈ I, ∀ v, ¬ F.contact x p (e (.inr ⟨q,v⟩))) ∧
        ∀ y ∈ J, ∀ v, G.contact y q v → v ∈ B q := by
    by_cases h : p ∈ S
    · obtain ⟨small,cover⟩ := ha p h
      obtain ⟨Ey,Dq,succ,incY,incQ⟩ := inner p (disjoint_left.mp hs h) (A p) small
      obtain ⟨J,R,B,hj,hje,hr,hsize,hb⟩ := succ
      refine ⟨J,R,B,hj,by simpa [h] using hsize,?_,?_⟩
      · intro y hy
        have no := disjoint_left.mp hje hy
        exact ⟨fun z => no (incY y (.inl z)),
          fun x hx a => no (incY y (.inr (cover x hx _ a)))⟩
      · intro q hq
        have no := disjoint_left.mp hr hq
        exact ⟨fun z => no (incQ q (.inl z)),(hb q hq).1,
          fun x hx v a => no (incQ q (.inr ⟨v,cover x hx _ a⟩)), (hb q hq).2⟩
    · exact ⟨∅,∅,fun _ => ∅,by simp,by simp [h],by simp,by simp⟩
  choose J R B hj hsize hnew hslot using choices
  let U := univ.filter fun z : P × Q => z.2 ∈ R z.1
  refine ⟨pack I J,U,fun z => B z.1 z.2,?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_,?_,?_⟩
  · exact ((F.promote e).pack_indep (G := G.exterior) I J).mpr
      ⟨hi,hj,fun x hx p y hy => (hnew p y hy).2 x hx⟩
  · rintro (x|⟨p,y⟩) hx hxE
    · exact disjoint_left.mp hiE (inl_mem_disjSum.mp hx) (he x hxE)
    · exact (hnew p y (by simpa [pack] using hx)).1 hxE
  · rintro ⟨p,q⟩ h
    exact (hslot p q (mem_filter.mp h).2).1
  · have total := sum_congr (s₁ := univ) rfl (fun p _ => hsize p)
    rw [sum_add_distrib,← mul_sum,← sum_filter] at total
    simp only [filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at total
    rw [pack_card,show U.card = _ from slot_count R,add_assoc,total,Nat.mul_comm S.card]
    exact sz
  · rintro ⟨p,q⟩ h
    obtain ⟨_,small,avoid,cover⟩ := hslot p q (mem_filter.mp h).2
    refine ⟨small,?_⟩
    rintro (x|⟨a,y⟩) hx v edge
    · exact (avoid x (inl_mem_disjSum.mp hx) v edge).elim
    · change a = p ∧ G.contact y q v at edge
      obtain ⟨rfl,adj⟩ := edge
      exact cover y (by simpa [pack] using hx) v adj


/-- The number of physical sites is unchanged by opening. -/
theorem open_order [Fintype V] [Fintype W] (equiv : Site Y Q V ≃ W) :
    Fintype.card (Site X P Y) + Fintype.card (P × Q) * Fintype.card V =
      Fintype.card X + Fintype.card P * Fintype.card W := by
  rw [← Fintype.card_congr equiv]
  simp [Site, Fintype.card_sigma]
  ring

end AlonThree.Frame

namespace AlonThree.Rise

open ShortClauses Finset

variable {C V X P : Type} [DecidableEq C] [DecidableEq V] [Fintype V] [Fintype C]
    {D s L loss M H : ℕ} {G : SimpleGraph V} (B : Block V G s L loss)
    {senders : Finset C} {mark : C → C → V → Prop}
    (T : Tester C (Record (data V senders mark H)) Record.active D loss 0)

/-- The generic opening hypothesis is supplied by the rise's reservation
theorem when at most M units are faulty. -/
theorem reserved_of_faults
    (hl : ∀ A : Finset C, A.card = H → ∃ r : Record (data V senders mark H),
      r.kept = univ \ A ∧ ∀ m ∈ r.kept, ∃ Z : Finset V, Z.card ≤ L ∧
        ∀ c, r.active c → ∀ v, mark c m v → v ∈ Z)
    (hm : 3 * M ≤ H) (hh : H ≤ Fintype.card C)
    {E : Finset (Frame.Site X P (Outer senders D V))}
    {lost : Finset (P × Slot senders D)} (p : P)
    (Ey : Finset (Outer senders D V)) (Dq : Finset (Slot senders D))
    (hy : ∀ y, Sum.inr ⟨p,y⟩ ∈ E → y ∈ Ey)
    (hq : ∀ q, (p,q) ∈ lost → q ∈ Dq)
    (hf : (frameFaults B Ey Dq).card ≤ M) :
    (frame B T).Reserved (physical senders D V) s L ((Fintype.card C-H)*(D*s)) (2*M)
      E lost p := by
  intro A small
  refine ⟨_,_,reservation B T hl hm hh Ey Dq hf A small,?_,?_⟩
  · rintro y (h|h)
    · exact mem_union_left _ (hy y h)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  · rintro q (h|⟨v,h⟩)
    · exact mem_union_left _ (hq q h)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        mem_image.mpr ⟨atSlot q v,h,rfl⟩⟩)

end AlonThree.Rise
