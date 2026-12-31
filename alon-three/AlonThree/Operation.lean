module

public import AlonThree.Tester

@[expose] public section

/-! The graph operation on the physical vertex set. An empty slot is represented by
sites without internal edges. The cap proof assumes only a cardinality
bound on its selected sites. -/
namespace AlonThree
open Finset

structure Board (C U V : Type) (D : ℕ) where
  old : SimpleGraph U
  color : U → Fin 3
  proper : ∀ ⦃u v⦄, old.Adj u v → color u ≠ color v
  site : C → Fin D → V ↪ U
  sender : C → Prop
  marks : C → U → Prop

namespace Board
variable {C U V R : Type} {D s L loss x k : ℕ} {active : R → C → Prop}
    [Fintype V] {G : SimpleGraph V} (A : Board C U V D)
    (B : Block V G s L loss) (T : Tester C R active D loss x)

def emits (u : U) (c : C) (d : Fin D) (j : Fin 4) : Prop :=
  A.sender c ∧ ∃ v, A.site c d v = u ∧ B.mark v = some j

def asserts (u : U) (b : T.Bit) (val : Bool) : Prop :=
  ∃ c d, ∃ j : Fin 3, A.emits B u c d j.succ ∧ T.clause c d j = (b, val)

def conflict (u v : U) : Prop :=
  (∃ b, A.asserts B T u b true ∧ A.asserts B T v b false) ∨
  ∃ c d, A.emits B u c d 0 ∧ A.marks c v

def graph : SimpleGraph U where
  Adj u v := A.old.Adj u v ∨
    (A.color u ≠ A.color v ∧ (A.conflict B T u v ∨ A.conflict B T v u))
  symm := by
    constructor
    rintro u v (h | ⟨hne, h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, h.symm⟩
  loopless := by
    constructor
    rintro u (h | h)
    · exact h.ne rfl
    · exact h.1 rfl

theorem proper_graph {u v : U} (h : (A.graph B T).Adj u v) : A.color u ≠ A.color v :=
  h.elim (fun e => A.proper e) And.left

variable [DecidableEq U]

def part (I : Finset U) (c : C) (d : Fin D) : Finset V :=
  univ.filter fun v => A.site c d v ∈ I

theorem decode (I : Finset U) (hi : (A.graph B T).IsIndepSet I)
    (colors : ∀ c d v, A.color (A.site c d v) = B.color v) :
    ∃ m : T.Bit → Bool, ∀ c, A.sender c → ∀ d (j : Fin 3),
      Reports B.color B.mark (A.part I c d) j.succ →
        m (T.clause c d j).1 = (T.clause c d j).2 := by
  have hc : ∀ u ∈ I, ∀ v ∈ I, ∀ b,
      A.asserts B T u b true → A.asserts B T v b false → A.color u = A.color v := by
    intro u hu v hv b h1 h2
    by_contra hn
    exact hi hu hv (fun h => hn (congrArg A.color h))
      (.inr ⟨hn, .inl (.inl ⟨b, h1, h2⟩)⟩)
  obtain ⟨m, hm⟩ := decode_assertions A.color I (A.asserts B T) hc
  refine ⟨m, ?_⟩
  rintro c hs d j ⟨u, hu, v, hv, ne, h1, h2⟩
  exact hm _ _ _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2
    (by rwa [colors, colors]) ⟨c, d, j, ⟨hs, u, rfl, h1⟩, rfl⟩
      ⟨c, d, j, ⟨hs, v, rfl, h2⟩, rfl⟩

/-- Occupied targets force every selected star to have the target color. -/
theorem star_color (I : Finset U) (hi : (A.graph B T).IsIndepSet I)
    (colors : ∀ c d v, A.color (A.site c d v) = B.color v)
    {c : C} (hs : A.sender c) {u : U} (hu : u ∈ I) (hm : A.marks c u) :
    ∀ d, ∀ v ∈ A.part I c d, B.mark v = some 0 → B.color v = A.color u := by
  intro d v hv h
  rw [← colors c d v]
  by_contra hn
  exact hi (mem_filter.mp hv).2 hu (fun e => hn (congrArg A.color e))
    (.inr ⟨hn, .inl (.inr ⟨c, d, ⟨hs, v, rfl, h⟩, hm⟩)⟩)

/-- A record assigns omitted locations to active retained senders. -/
structure Ledger (A : Board C U V D) (active : R → C → Prop) (x kept : ℕ) where
  retain : R → Finset C
  count : ∀ r, (retain r).card = kept
  bundle : R → C → Finset U
  assigned : R → C → Finset U
  size : ∀ r c, c ∈ retain r → (bundle r c).card ≤ x
  budget : ∀ r c, c ∈ retain r → (assigned r c).card ≤ D
  payer : ∀ r c, c ∈ retain r → ∀ u ∈ assigned r c, active r c ∧ A.sender c ∧ A.marks c u
  cover : ∀ r u, ∃ c ∈ retain r,
    (∃ d v, A.site c d v = u) ∨ u ∈ bundle r c ∨ u ∈ assigned r c

def counted (I : Finset U) (c : C) (Z W : Finset U) : Finset U :=
  ((univ.biUnion fun d => (A.part I c d).map (A.site c d)) ∪ (I ∩ Z)) ∪ (I ∩ W)

theorem counted_le (I : Finset U) (c : C) (Z W : Finset U) :
    (A.counted I c Z W).card ≤ (∑ d, (A.part I c d).card) + (I ∩ Z).card + (I ∩ W).card := by
  unfold counted
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (le_refl _))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (le_refl _))
  exact card_biUnion_le.trans (by simp)

/-- The cap also applies to arbitrary latent slot subsets. -/
theorem cap {kept : ℕ} (P : Ledger A active x kept)
    (colors : ∀ c d v, A.color (A.site c d v) = B.color v)
    (copies : ∀ c, A.sender c → ∀ d v w, G.Adj v w →
      A.old.Adj (A.site c d v) (A.site c d w))
    (hk : D * s ≤ k)
    (oldCap : ∀ J : Finset U, A.old.IsIndepSet J →
      (∀ c d, (A.part J c d).card ≤ s) →
      ∀ r c, c ∈ P.retain r →
        (∑ d, (A.part J c d).card) + (J ∩ P.bundle r c).card ≤ k)
    (I : Finset U) (hi : (A.graph B T).IsIndepSet I)
    (latent : ∀ c, ¬A.sender c → ∀ d, (A.part I c d).card ≤ s) :
    I.card ≤ kept * k := by
  have old : A.old.IsIndepSet I := fun _ hu _ hv ne h => hi hu hv ne (.inl h)
  have ind (c : C) (hc : A.sender c) (d : Fin D) : G.IsIndepSet (A.part I c d) := by
    intro u hu v hv ne adj
    have h := copies c hc d u v adj
    exact old (mem_filter.mp hu).2 (mem_filter.mp hv).2 h.ne h
  have bounds (c : C) (d : Fin D) : (A.part I c d).card ≤ s := by
    by_cases h : A.sender c
    · exact B.cap _ (ind c h d)
    · exact latent c h d
  obtain ⟨m, hl⟩ := A.decode B T I hi colors
  let r := T.decode m
  let cost := fun c => A.counted I c (P.bundle r c) (P.assigned r c)
  rw [← P.count r]
  apply cover_cap I _ cost
  · intro u hu
    obtain ⟨c, hc, h⟩ := P.cover r u
    refine mem_biUnion.mpr ⟨c, hc, ?_⟩
    rcases h with ⟨d, v, rfl⟩ | hz | hw
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨d, mem_univ _,
        mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hu, hz⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hu, hw⟩)
  · intro c hc
    apply (A.counted_le I c (P.bundle r c) (P.assigned r c)).trans
    have h := oldCap I old bounds r c hc
    by_cases empty : (I ∩ P.assigned r c).card = 0
    · rwa [empty, add_zero]
    obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
    obtain ⟨huI, huA⟩ := mem_inter.mp hu
    obtain ⟨ha, hs, hm⟩ := P.payer r c hc u huA
    exact T.charge B c m _ (ind c hs) k _ _ hk
      ((card_le_card inter_subset_right).trans (P.size r c hc))
      ((card_le_card inter_subset_right).trans (P.budget r c hc))
      h (hl c hs) (fun _ => ha)
      (fun _ => ⟨A.color u, A.star_color B T I hi colors hs huI hm⟩)

omit [DecidableEq U] in
/-- Choose requests before selecting any sites. -/
theorem honest (r : R) :
    ∃ request : C → Fin D → Fin 4, (∀ c d, request c d = 0 ↔ active r c) ∧
      ∀ I : Finset U, A.old.IsIndepSet I →
      (∀ c, active r c → ∀ u ∈ I, ¬A.marks c u) →
      (∀ c, A.sender c → ∀ d v, A.site c d v ∈ I →
        B.mark v = none ∨ B.mark v = some (request c d)) →
      (A.graph B T).IsIndepSet I := by
  obtain ⟨m, req, star, valid⟩ := T.requests r
  refine ⟨req, star, ?_⟩
  intro I old avoid chosen
  have eq (u : U) (hu : u ∈ I) (c : C) (d : Fin D) (j : Fin 4)
      (h : A.emits B u c d j) : req c d = j := by
    obtain ⟨hs, v, rfl, hm⟩ := h
    rcases chosen c hs d v hu with hn | he
    · rw [hn] at hm
      contradiction
    · exact Option.some.inj (he.symm.trans hm)
  have lit (u : U) (hu : u ∈ I) (b : T.Bit) (t : Bool)
      (h : A.asserts B T u b t) : m b = t := by
    obtain ⟨c,d,j,hj,hb⟩ := h
    have e := valid c d j (eq u hu c d _ hj)
    rwa [hb] at e
  have safe (u : U) (hu : u ∈ I) (v : U) (hv : v ∈ I) : ¬A.conflict B T u v := by
    rintro (⟨b, hb, hf⟩ | ⟨c,d,he,hm⟩)
    · exact Bool.noConfusion ((lit u hu b true hb).symm.trans (lit v hv b false hf))
    · exact avoid c ((star c d).mp (eq u hu c d 0 he)) v hv hm
  intro u hu v hv ne adj
  exact adj.elim (old hu hv ne) (fun h => h.2.elim (safe u hu v hv) (safe v hv u hu))

end Board
end AlonThree
