module

public import AlonThree.Placement
public import AlonThree.RiseFrame
public import AlonThree.DescentLedger

@[expose] public section

/-! # Promoting the sender blocks of a shared placement -/
namespace AlonThree.Descent
open Finset Rise

variable {C V Z R : Type} {D s L loss x k kept : ℕ} [Fintype V]
    {G : SimpleGraph V} (B : Block V G s L loss)
    (F : Frame Z (C × Fin D) V) (col : Z → Fin 3)
    (proper : ∀ ⦃z w⦄, F.exterior.Adj z w → col z ≠ col w)
    (contact : ∀ z p v, F.contact z p v → col z ≠ B.color v)
    (senders : Finset C)

abbrev Space (Z C V : Type) (D : ℕ) := Z ⊕ (C × Fin D × V)

def oldEdge : Space Z C V D → Space Z C V D → Prop
  | .inl z, .inl w => F.exterior.Adj z w
  | .inl z, .inr (c,d,v) => F.contact z (c,d) v
  | .inr (c,d,v), .inl z => F.contact z (c,d) v
  | .inr (c,d,v), .inr (e,f,w) => c ∈ senders ∧ c = e ∧ d = f ∧ G.Adj v w

variable (marks : C → Space Z C V D → Prop)

def board (proper : ∀ ⦃z w⦄, F.exterior.Adj z w → col z ≠ col w)
    (contact : ∀ z p v, F.contact z p v → col z ≠ B.color v) :
    Board C (Space Z C V D) V D where
  old := {
    Adj := oldEdge (G := G) F senders
    symm := by
      constructor
      rintro (z|⟨c,d,v⟩) (w|⟨e,f,u⟩) h
      · exact F.exterior.symm.symm _ _ h
      · exact h
      · exact h
      · obtain ⟨hc,rfl,rfl,h⟩ := h
        exact ⟨hc,rfl,rfl,h.symm⟩
    loopless := by
      constructor
      rintro (z|⟨c,d,v⟩) h
      · exact F.exterior.loopless.irrefl _ h
      · exact h.2.2.2.ne rfl }
  color := Sum.elim col fun u => B.color u.2.2
  proper := by
    rintro (z|⟨c,d,v⟩) (w|⟨e,f,u⟩) h
    · exact proper h
    · exact contact _ _ _ h
    · exact (contact _ _ _ h).symm
    · exact B.proper h.2.2.2
  site c d := ⟨fun v => .inr (c,d,v),fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2⟩
  sender c := c ∈ senders
  marks := marks

variable [DecidableEq C] {active : R → C → Prop} (T : Tester C R active D loss x)
local notation "A" => board B F col senders marks proper contact
abbrev Outside (Z : Type) (senders : Finset C) (D : ℕ) (V : Type) :=
  Z ⊕ Outer senders D V

def incl : Outside Z senders D V → Space Z C V D :=
  Sum.map id Subtype.val

def embed : Frame.Site (Outside Z senders D V) (Slot senders D) V ↪ Space Z C V D where
  toFun := Sum.elim (incl senders) fun z => .inr (atSlot z.1 z.2)
  inj' := by
    rintro ((x|x)|⟨p,v⟩) ((y|y)|⟨q,w⟩) h <;> simp [incl,atSlot] at h ⊢
    · exact h
    · exact Subtype.ext h
    · exact (pFalse x q w h).elim
    · exact (pFalse y p v h.symm).elim
    · obtain ⟨a,b,c⟩ := h
      exact ⟨Subtype.ext (Prod.ext a b), c⟩
  where
    pFalse (y : Outer senders D V) (q : Slot senders D) (w : V)
        (h : y.val = (q.val.1,q.val.2,w)) : False :=
      q.property ((congrArg Prod.fst h) ▸ y.property)

def frame : Frame (Outside Z senders D V) (Slot senders D) V where
  exterior := ((A).graph B T).comap (incl senders)
  contact z p v := ((A).graph B T).Adj (incl senders z) (.inr (atSlot p v))


omit [DecidableEq C] in
theorem no_conflict (p : Slot senders D) (v : V) (u : Space Z C V D) :
    ¬ (A).conflict B T (.inr (atSlot p v)) u := by
  have no (c d j) : ¬ (A).emits B (.inr (atSlot p v)) c d j := by
    rintro ⟨hc,w,e,_⟩
    have eq : (c,d,w) = atSlot p v := Sum.inr.inj e
    exact p.property (show (atSlot p v).1 ∈ senders from (congrArg Prod.fst eq) ▸ hc)
  rintro (⟨_,⟨c,d,j,e,_⟩,_⟩ | ⟨c,d,e,_⟩) <;> exact no c d _ e

variable [Fintype C] [DecidableEq V] [DecidableEq Z]
local notation "F₀" => frame B F col proper contact senders marks T

theorem cap (ledger : Board.Ledger A active x kept) (hk : D*s ≤ k)
    (oldCap : ∀ J : Finset (Space Z C V D), (A).old.IsIndepSet J →
      (∀ c d, ((A).part J c d).card ≤ s) →
      ∀ r c, c ∈ ledger.retain r →
        (∑ d, ((A).part J c d).card) + (J ∩ ledger.bundle r c).card ≤ k) :
    (F₀).Cap s (kept*k) := by
  intro I U hi hu hc
  let e := embed (Z := Z) (V := V) (D := D) senders
  rw [← Frame.pack_card, ← card_map (f := e)]
  refine Board.cap A B T ledger (fun _ _ _ => rfl)
    (fun _ hs _ _ _ h => ⟨hs,rfl,rfl,h⟩) hk oldCap _ ?_ ?_
  · intro x' hx y hy ne adj
    obtain ⟨i,hmi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hmj,rfl⟩ := mem_map.mp hy
    rcases i with i|⟨p,v⟩ <;> rcases j with j|⟨q,w⟩ <;> simp [Frame.pack] at hmi hmj
    · exact hi hmi hmj (fun h => ne (by rw [h])) adj
    · exact hc i hmi q w hmj adj
    · exact hc j hmj p v hmi adj.symm
    · rcases adj with h | ⟨_,h|h⟩
      · exact p.property h.1
      · exact no_conflict B F col proper contact senders marks T p v _ h
      · exact no_conflict B F col proper contact senders marks T q w _ h
  · intro c h d
    let p : Slot senders D := ⟨(c,d),h⟩
    refine (card_le_card ?_).trans (hu p)
    intro v hv
    have hm : e (.inr ⟨p,v⟩) ∈ (Frame.pack I U).map e := (mem_filter.mp hv).2
    rw [mem_map'] at hm
    simpa [Frame.pack] using hm

section Shared
variable {S K X : Type} [Fintype K] [Fintype X] [DecidableEq K] [DecidableEq X]
    (Lyt : Placement.Layout S C K X (Fin D))
    (child : Frame X (Fin D) V)
    (hc : ∀ ⦃u v⦄, child.exterior.Adj u v → Lyt.color u ≠ Lyt.color v)
    (ht : ∀ u p v, child.contact u p v → Lyt.color u ≠ B.color v)
    (mask : C → Space (K × X) C V D → Prop)

def sharedBoard : Board C (Space (K × X) C V D) V D :=
  board B (Lyt.shared child) (fun z => Lyt.color z.2) senders mask
    (fun _ _ h => Lyt.proper child hc h)
    (fun _ _ _ h => Lyt.proper_contact child B.color ht h)

local notation "Q" => sharedBoard B senders Lyt child hc ht mask

omit [Fintype C] in
open scoped Classical in
theorem shared_old_cap (bound : child.Cap s k)
    (J : Finset (Space (K × X) C V D)) (hi : (Q).old.IsIndepSet J)
    (hu : ∀ c d, ((Q).part J c d).card ≤ s) (σ : S) (c : C)
    (W : Finset (Space (K × X) C V D))
    (hw : ∀ z ∈ W, ∃ u, z = .inl (Lyt.put σ c u)) :
    (∑ d, ((Q).part J c d).card) + (J ∩ W).card ≤ k := by
  let I := univ.filter fun z => (Sum.inl z : Space (K × X) C V D) ∈ J
  let U := fun p : C × Fin D => (Q).part J p.1 p.2
  have ind : (Lyt.shared child).exterior.IsIndepSet I := by
    intro u h v h' ne edge
    exact hi (mem_filter.mp h).2 (mem_filter.mp h').2
      (fun e => ne (Sum.inl.inj e)) edge
  have safe : ∀ z ∈ I, ∀ p, ∀ v ∈ U p, ¬ (Lyt.shared child).contact z p v := by
    rintro z hz ⟨i,d⟩ v hv edge
    exact hi (mem_filter.mp hz).2 (mem_filter.mp hv).2 (by intro e; cases e) edge
  have cap' := Lyt.copy_cap child bound σ c I U ind (fun p => hu p.1 p.2) safe
  rw [add_comm]
  refine le_trans (Nat.add_le_add_right ?_ _) cap'
  let f : K × X ↪ Space (K × X) C V D := ⟨Sum.inl, fun _ _ e => Sum.inl.inj e⟩
  rw [← card_map (f := f)]
  apply card_le_card
  intro z hz
  obtain ⟨hj,hz'⟩ := mem_inter.mp hz
  obtain ⟨u,rfl⟩ := hw z hz'
  refine mem_map.mpr ⟨Lyt.put σ c u, ?_,rfl⟩
  simp only [mem_filter]
  exact ⟨mem_filter.mpr ⟨mem_univ _,hj⟩,u,rfl⟩


theorem shared_cap (bound : child.Cap s k) (hk : D*s ≤ k)
    (ledger : Board.Ledger Q active x kept)
    (bundle : ∀ r c, c ∈ ledger.retain r → ∃ σ, ∀ z ∈ ledger.bundle r c,
      ∃ u, z = .inl (Lyt.put σ c u)) :
    (frame B (Lyt.shared child) (fun z => Lyt.color z.2)
      (fun _ _ h => Lyt.proper child hc h)
      (fun _ _ _ h => Lyt.proper_contact child B.color ht h)
      senders mask T).Cap s (kept*k) := by
  apply cap _ _ _ _ _ _ _ _ ledger hk
  intro J hi hu r c h
  obtain ⟨σ,hσ⟩ := bundle r c h
  exact shared_old_cap B senders Lyt child hc ht mask bound J hi hu σ c _ hσ

end Shared
end AlonThree.Descent
