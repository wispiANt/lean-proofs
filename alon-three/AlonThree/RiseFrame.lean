module

public import AlonThree.Rise
public import AlonThree.Frame

@[expose] public section

/-! # Leaving nonsender blocks open in a rise

Physical sites retain the coordinates of the filled block. Only sender
blocks receive their internal edges. The cap therefore controls arbitrary
sets of at most s coordinates per slot.
-/

namespace AlonThree.Rise
open Finset ShortClauses

variable {C V : Type} {D s L loss H M : ℕ} {senders : Finset C}

abbrev Outer (S : Finset C) (D : ℕ) (V : Type) := {u : C × Fin D × V // u.1 ∈ S}
abbrev Slot (S : Finset C) (D : ℕ) := {p : C × Fin D // p.1 ∉ S}

def atSlot (p : Slot senders D) (v : V) : C × Fin D × V := (p.val.1,p.val.2,v)

variable [DecidableEq C]

def physical (S : Finset C) (D : ℕ) (V : Type) :
    Frame.Site (Outer S D V) (Slot S D) V ≃ C × Fin D × V where
  toFun := Sum.elim Subtype.val (fun z => atSlot z.1 z.2)
  invFun u := if h : u.1 ∈ S then .inl ⟨u,h⟩ else .inr ⟨⟨(u.1,u.2.1),h⟩,u.2.2⟩
  left_inv := by
    rintro (⟨u,h⟩|⟨⟨⟨c,d⟩,h⟩,v⟩)
    · simp [h]
    · change c ∉ S at h
      simp [atSlot,h]
  right_inv := by intro u; dsimp only; split <;> rfl

variable [Fintype C]

def merge (I : Finset (Outer senders D V)) (U : Slot senders D → Finset V) :=
  (Frame.pack I U).map (physical senders D V).toEmbedding

theorem merge_card (I : Finset (Outer senders D V)) (U : Slot senders D → Finset V) :
    (merge I U).card = I.card + ∑ p, (U p).card := by
  rw [merge,card_map,Frame.pack_card]

@[simp] theorem merge_outer (I : Finset (Outer senders D V)) (U : Slot senders D → Finset V)
    (x : Outer senders D V) : x.val ∈ merge I U ↔ x ∈ I := by
  change (physical senders D V).toEmbedding (.inl x) ∈
    (Frame.pack I U).map (physical senders D V).toEmbedding ↔ _
  rw [mem_map']
  simp [Frame.pack]

@[simp] theorem merge_slot (I : Finset (Outer senders D V)) (U : Slot senders D → Finset V)
    (p : Slot senders D) (v : V) : atSlot p v ∈ merge I U ↔ v ∈ U p := by
  change (physical senders D V).toEmbedding (.inr ⟨p,v⟩) ∈
    (Frame.pack I U).map (physical senders D V).toEmbedding ↔ _
  rw [mem_map']
  simp [Frame.pack]

variable [Fintype V] {G : SimpleGraph V} (B : Block V G s L loss)
    {mark : C → C → V → Prop}

/-- The board before the latent slot edges are added. -/
def bare (S : Finset C) (marks : C → C → V → Prop) (D : ℕ) :
    Board C (C × Fin D × V) V D where
  old := {
    Adj := fun u v => u.1 ∈ S ∧ (board B S marks D).old.Adj u v
    symm := by
      constructor
      rintro u v ⟨h,a⟩
      exact ⟨(show u.1 = v.1 from a.1) ▸ h,a.symm⟩
    loopless := by constructor; exact fun u h => h.2.ne rfl }
  color u := B.color u.2.2
  proper := fun _ _ h => B.proper h.2.2.2
  site := (board B S marks D).site
  sender c := c ∈ S
  marks c u := marks c u.1 u.2.2

variable (T : Tester C (Record (data V senders mark H)) Record.active D loss 0)

def frame : Frame (Outer senders D V) (Slot senders D) V where
  exterior := ((bare B senders mark D).graph B T).induce {u | u.1 ∈ senders}
  contact x p v := ((bare B senders mark D).graph B T).Adj x.val (atSlot p v)

omit [Fintype C] [DecidableEq C] in
private theorem sender_of_emit {u : C × Fin D × V} {a : C} {d : Fin D} {j : Fin 4}
    (h : (bare B senders mark D).emits B u a d j) : u.1 ∈ senders := by
  obtain ⟨hs,v,rfl,_⟩ := h
  exact hs

theorem sender_of_conflict {u v : C × Fin D × V}
    (h : (bare B senders mark D).conflict B T u v) : u.1 ∈ senders := by
  rcases h with ⟨_,⟨_,_,_,e,_⟩,_⟩ | ⟨_,_,e,_⟩ <;> exact sender_of_emit B e

theorem no_slot_edges (p q : Slot senders D) (v w : V) :
    ¬ ((bare B senders mark D).graph B T).Adj (atSlot p v) (atSlot q w) := by
  rintro (h | ⟨_, a|b⟩)
  · exact p.property h.1
  · exact p.property (sender_of_conflict B T a)
  · exact q.property (sender_of_conflict B T b)

theorem frame_cap : (frame B T).Cap s ((Fintype.card C-H)*(D*s)) := by
  classical
  let A := bare B senders mark D
  let P := ledger B senders mark D H
  let Q : Board.Ledger A (Record.active (P := data V senders mark H)) 0 (Fintype.card C-H) :=
    ⟨P.retain,P.count,P.bundle,P.assigned,P.size,P.budget,P.payer,P.cover⟩
  intro I U hi hu hc
  rw [← merge_card]
  refine Board.cap A B T Q (fun _ _ _ => rfl)
    (fun _ hs _ _ _ h => ⟨hs,rfl,rfl,h⟩) le_rfl ?_ _ ?_ ?_
  · intro J _ bounds r c _
    have h := sum_le_sum (s := univ) (fun d _ => bounds c d)
    simpa [Q,P,ledger] using h
  · intro x hx y hy ne adj
    obtain ⟨i,hmi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hmj,rfl⟩ := mem_map.mp hy
    rcases i with i|⟨p,v⟩ <;> rcases j with j|⟨q,w⟩ <;> simp [Frame.pack] at hmi hmj
    · exact hi hmi hmj (fun h => ne (by rw [h])) adj
    · exact hc i hmi q w hmj adj
    · exact hc j hmj p v hmi adj.symm
    · exact no_slot_edges B T p q v w adj
  · intro c h d
    let p : Slot senders D := ⟨(c,d),h⟩
    refine (card_le_card ?_).trans (hu p)
    intro v hv
    exact (merge_slot I U p v).mp (mem_filter.mp hv).2

theorem contact_mark {x : Outer senders D V} {p : Slot senders D} {v : V}
    (h : (frame B T).contact x p v) :
    B.mark x.val.2.2 = some 0 ∧ mark x.val.1 p.val.1 v := by
  rcases h with h | ⟨_,h|h⟩
  · have eq : x.val.1 = p.val.1 := h.2.1
    exact (p.property (eq ▸ x.property)).elim
  · rcases h with ⟨_,_,⟨_,_,_,e,_⟩⟩ | ⟨c,d,⟨_,w,eq,hw⟩,hm⟩
    · exact (p.property (sender_of_emit B e)).elim
    · change (c,d,w) = x.val at eq
      rw [← eq]
      exact ⟨hw,hm⟩
  · exact (p.property (sender_of_conflict B T h)).elim

variable [DecidableEq V]

def restrictOuter (S : Finset C) (J : Finset (C × Fin D × V)) : Finset (Outer S D V) :=
  univ.filter fun x => x.val ∈ J

def retainedSlots (S : Finset C) (D : ℕ) (kept : Finset C) : Finset (Slot S D) :=
  univ.filter fun p => p.val.1 ∈ kept

/-- Forgetting the selected sites inside kept slots and counting each slot
at its full value preserves the total. -/
theorem restrict_card (S : Finset C) (J : Finset (C × Fin D × V)) (kept : Finset C)
    (h : ∀ c d, (part J c d).card = if c ∈ kept then s else 0) :
    (restrictOuter S J).card + s * (retainedSlots S D kept).card = kept.card * (D*s) := by
  let U := fun p : Slot S D => part J p.val.1 p.val.2
  have eq : merge (restrictOuter S J) U = J := by
    ext u
    by_cases hc : u.1 ∈ S
    · rw [merge_outer _ _ (⟨u,hc⟩ : Outer S D V)]
      simp [restrictOuter]
    · let p : Slot S D := ⟨(u.1,u.2.1),hc⟩
      exact (merge_slot _ U p u.2.2).trans mem_part
  have full := card_of_parts J kept h
  have size := merge_card (restrictOuter S J) U
  rw [eq,full] at size
  have slots : (∑ p, (U p).card) = s * (retainedSlots S D kept).card := by
    simp only [U,h]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
    rfl
  rw [slots] at size
  exact size.symm

/-- Site erasures in sender blocks together with whole-slot erasures. -/
noncomputable def frameFaults (E : Finset (Outer senders D V)) (P : Finset (Slot senders D)) :=
  faults B (E.map (Function.Embedding.subtype _)) ∪ P.image (fun p => p.val.1)

variable (hl : ∀ X : Finset C, X.card = H → ∃ r : Record (data V senders mark H),
      r.kept = univ \ X ∧ ∀ m ∈ r.kept, ∃ Z : Finset V, Z.card ≤ L ∧
        ∀ c, r.active c → ∀ v, mark c m v → v ∈ Z)
    (hm : 3 * M ≤ H) (hh : H ≤ Fintype.card C)

include hl hm hh in
/-- Reserve extra physical sites by avoiding their entire unit. For sites
in a slot this avoids the whole slot, as required when opening a parent. -/
theorem reservation (E : Finset (Outer senders D V)) (P : Finset (Slot senders D))
    (hf : (frameFaults B E P).card ≤ M)
    (extra : Finset (C × Fin D × V)) (he : extra.card ≤ 2 * M) :
    (frame B T).Success s L ((Fintype.card C-H)*(D*s))
      (E ∪ (univ.filter fun x => x.val ∈ extra))
      (P ∪ (univ.filter fun p => p.val.1 ∈ extra.image Prod.fst)) := by
  let E' : Finset (C × Fin D × V) := E.map (Function.Embedding.subtype _)
  have size : (frameFaults B E P ∪ extra.image Prod.fst).card ≤ H := by
    refine (card_union_le _ _).trans ?_
    have : (extra.image Prod.fst).card ≤ extra.card := card_image_le
    omega
  obtain ⟨X, sub, _, hX⟩ := exists_subsuperset_card_eq (subset_univ _) size (by simpa using hh)
  obtain ⟨r, hr, light⟩ := hl X hX
  have safe (c : C) (hc : c ∈ r.kept) : c ∉ frameFaults B E P ∪ extra.image Prod.fst := by
    rw [hr] at hc
    exact fun h => (mem_sdiff.mp hc).2 (sub h)
  have good (c : C) (hc : c ∈ r.kept) (d : Fin D) : ¬ B.bad (part E' c d) :=
    fun h => safe c hc (mem_union_left _ (mem_union_left _ ((mem_faults B).mpr ⟨d,h⟩)))
  have covers (m : C) : ∃ Z : Finset V, Z.card ≤ L ∧
      (m ∈ r.kept → ∀ c, r.active c → ∀ v, mark c m v → v ∈ Z) := by
    by_cases h : m ∈ r.kept
    · obtain ⟨Z,hZ,hc⟩ := light m h
      exact ⟨Z,hZ,fun _ => hc⟩
    exact ⟨∅, by simp, fun hm => (h hm).elim⟩
  choose Z zsize zcover using covers
  obtain ⟨req, star, honest⟩ := (board B senders mark D).honest B T r
  have choice (c : C) (d : Fin D) : ∃ W : Finset V,
      G.IsIndepSet W ∧ W.card = (if c ∈ r.kept then s else 0) ∧
      ∀ v ∈ W, c ∈ r.kept ∧ v ∉ part E' c d ∧ v ∉ Z c ∧
        (B.mark v = none ∨ B.mark v = some (req c d)) := by
    by_cases hc : c ∈ r.kept
    · obtain ⟨W,hi,hd,hz,report⟩ := B.select _ (good c hc d) (Z c)
        ((zsize c).trans (by omega)) (req c d)
      exact ⟨W,hi.isIndepSet,by simpa [hc] using hi.card_eq,
        fun v hv => ⟨hc,disjoint_left.mp hd hv,disjoint_left.mp hz hv,report v hv⟩⟩
    · refine ⟨∅, ?_, by simp [hc], by simp⟩
      intro v hv
      exact (notMem_empty v hv).elim
  choose W hw using choice
  let J := univ.filter fun u : C × Fin D × V => u.2.2 ∈ W u.1 u.2.1
  have mem (c : C) (d : Fin D) (v : V) : (c,d,v) ∈ J ↔ v ∈ W c d := by simp [J]
  have parts (c : C) (d : Fin D) : part J c d = W c d := by
    ext v
    exact mem_part.trans (mem c d v)
  have old := old_indep B senders mark J (fun c d => by rw [parts]; exact (hw c d).1)
  have hi : ((board B senders mark D).graph B T).IsIndepSet J := by
    apply honest J old
    · rintro a ha ⟨c,d,v⟩ hv h
      obtain ⟨hc,_,hz,_⟩ := (hw c d).2.2 v ((mem c d v).mp hv)
      exact hz (zcover c hc a ha v h)
    · intro c _ d v hv
      exact ((hw c d).2.2 v ((mem c d v).mp hv)).2.2.2
  refine ⟨restrictOuter senders J, retainedSlots senders D r.kept,
    fun p => Z p.val.1, ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro x hx y hy ne edge
    apply hi (mem_filter.mp hx).2 (mem_filter.mp hy).2 (fun e => ne (Subtype.ext e))
    exact edge.imp And.right id
  · intro x hx h
    obtain ⟨hc,hE,_⟩ := (hw x.val.1 x.val.2.1).2.2 x.val.2.2
      ((mem _ _ _).mp (mem_filter.mp hx).2)
    rcases mem_union.mp h with h|h
    · exact hE (mem_part.mpr (mem_map.mpr ⟨x,h,rfl⟩))
    · exact safe _ hc (mem_union_right _ (mem_image.mpr ⟨_,(mem_filter.mp h).2,rfl⟩))
  · intro p hp h
    apply safe _ (mem_filter.mp hp).2
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨p,h,rfl⟩))
    · exact mem_union_right _ (mem_filter.mp h).2
  · rw [← kept_card r]
    exact restrict_card senders J r.kept (fun c d => by rw [parts]; exact (hw c d).2.1)
  · intro p hp
    refine ⟨zsize _,?_⟩
    intro x hx v h
    obtain ⟨hmx,hmv⟩ := contact_mark B T h
    have msg := ((hw x.val.1 x.val.2.1).2.2 x.val.2.2
      ((mem _ _ _).mp (mem_filter.mp hx).2)).2.2.2
    rw [hmx] at msg
    have hact := (star x.val.1 x.val.2.1).mp (by simpa [eq_comm] using msg)
    exact zcover _ (mem_filter.mp hp).2 _ hact v hmv


include hl hm hh in
theorem frame_success (E : Finset (Outer senders D V)) (P : Finset (Slot senders D))
    (hf : (frameFaults B E P).card ≤ M) :
    (frame B T).Success s L ((Fintype.card C-H)*(D*s)) E P := by
  simpa using reservation B T hl hm hh E P hf ∅ (by simp)

omit [DecidableEq V] in
private theorem outer_adj (x : Outer senders D V) (y : C × Fin D × V) :
    ((bare B senders mark D).graph B T).Adj x.val y ↔
      ((board B senders mark D).graph B T).Adj x.val y :=
  ⟨Or.imp And.right id, Or.imp (fun h => ⟨x.property,h⟩) id⟩

omit [DecidableEq V] in
/-- Filling precisely recovers the graph of the raised block under the
canonical identification of the physical sites. -/
theorem fill_adj (x y : Frame.Site (Outer senders D V) (Slot senders D) V) :
    ((frame B T).fill G).Adj x y ↔
      ((board B senders mark D).graph B T).Adj
        (physical senders D V x) (physical senders D V y) := by
  rcases x with x|⟨p,v⟩ <;> rcases y with y|⟨q,w⟩
  · exact outer_adj B T x y.val
  · exact outer_adj B T x (atSlot q w)
  · exact ⟨fun h => ((outer_adj B T y (atSlot p v)).mp h).symm,
      fun h => (outer_adj B T y (atSlot p v)).mpr h.symm⟩
  · change p = q ∧ G.Adj v w ↔
      ((board B senders mark D).graph B T).Adj (atSlot p v) (atSlot q w)
    constructor
    · rintro ⟨rfl,adj⟩
      exact .inl ⟨rfl,rfl,adj⟩
    · rintro (h|h)
      · exact ⟨Subtype.ext (Prod.ext h.1 h.2.1),h.2.2⟩
      · exact (no_slot_edges B T p q v w (.inr h)).elim

end AlonThree.Rise
