module

public import Alspach.LongSwitch

@[expose] public section

/-!
# Bryant–Horsley 2009 ("Long"), Lemma 3.3, `n` odd

Source: D. Bryant and D. Horsley, *Decompositions of complete graphs into long cycles* (Long),
Bull. London Math. Soc. 41(5) (2009), 927–934, doi:10.1112/blms/bdp069; Lemma 3.3, pages 930–932.

**Long Lemma 3.3.** Let `b₁ < a₂`. Suppose an `(M)*`-packing of `K_n` has a leave `L` with two
distinct decompositions, `{A₁, A₂}` into an `a₁`-cycle and an `a₂`-cycle and `{B₁, B₂}` into a
`b₁`-cycle and a `b₂`-cycle. Then some `(M)*`-packing has a leave `L'` such that
(i) `L'` has the same degree sequence as `L` and decomposes into an `(a₁+1)`-cycle and an
`(a₂−1)`-cycle; or
(ii) `L'` has the same degree sequence as `L` and has two distinct decompositions, one into an
`a₁`-cycle and an `a₂`-cycle and the other into a `(b₁+1)`-cycle and a `(b₂−1)`-cycle.

Encoding (as in `long_lemma_3_2`):
* "same degree sequence": for a leave that is two edge-disjoint cycles, the degree-4 vertices
  are the shared vertices. The new pair's shared vertices are the image of the shared
  vertices of `A₁, A₂` under a permutation `σ`. The total length is also unchanged (it is
  `a₁ + a₂` in both outcomes), so the number of vertices of degree 4, 2 and 0 is unchanged.
* "two distinct decompositions `{A₁, A₂} ≠ {B₁, B₂}`": as unordered pairs of edge sets,
  `¬ ((E A₁ = E B₁ ∧ E A₂ = E B₂) ∨ (E A₁ = E B₂ ∧ E A₂ = E B₁))`.

Proof. This follows Long; the path walk of Case 2 is organised as an induction along `A₂`.
Colour each edge of `A₂` by whether it lies in `B₁`.
* If no `A₂`-edge lies in `B₁`, then `A₂ = B₂` and `A₁ = B₁`, which contradicts distinctness.
  So some vertex `d` has an `A₂`-edge in `B₁` (`d ∈ S` in Long's notation).
* `b₁ < a₂` gives a vertex `c₀ ∈ A₂ \ B₁`. Walk along `A₂` from `c₀` towards `d`. At an edge `vw`
  of `A₂` with `v ∉ B₁`:
  - if `w` has an `A₂`-edge in `B₁`, that is Long's Case 1 (one call to Lemma 3.2);
  - else if `w ∉ B₁`, move on to `w`;
  - else (Long's Case 2 step) Lemma 3.2 at `(v, w)` either finishes, or it replaces `w` by `v`
    in `A₁` and in `B₁`. The colours of the `A₂`-edges do not change, `w ∉ B₁` afterwards, and
    the walk continues from `w`.
  Long's trivial edge case: if `b₁ + 1 = a₂` (so `b₂ = a₁ + 1`), then `{B₂, B₁}` already gives
  outcome (i) with `P' = P`. Otherwise Case 1's new `B₁'` has length `b₁ + 1 < a₂`, which makes
  the two new decompositions distinct.
-/

namespace Alspach

section LongL33

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace L33

/-! ## Neighbours in one cycle -/

theorem form1_nbr {w y z : V} {m : List V} (hnd : (w :: y :: (m ++ [z])).Nodup) (t : V) :
    s(w, t) ∈ cycleEdges (w :: y :: (m ++ [z])) ↔ t = y ∨ t = z := by
  have hw : w ∉ y :: (m ++ [z]) := (List.nodup_cons.1 hnd).1
  have hzw : z ≠ w := fun h => hw (by rw [h]; simp)
  rw [ce_cc, lastOr_cons_append_single]
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Sym2.congr_right.1 h)
    · exact absurd h (not_mem_pe hw)
    · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1.symm hzw
      · exact Or.inr h2
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inr (by rw [h]; exact Sym2.eq_swap))

/-- A vertex of a cycle has exactly two neighbours in it. -/
theorem nbrs {X : List V} (hX : IsCycleList X) {w : V} (hw : w ∈ X) :
    ∃ y z, y ≠ z ∧ ∀ t, s(w, t) ∈ cycleEdges X ↔ t = y ∨ t = z := by
  obtain ⟨y, m, z, hP, hE⟩ := exists_form1 hX hw
  have hnd := hP.nodup_iff.2 hX.1
  refine ⟨y, z, ?_, fun t => ?_⟩
  · intro h
    have h1 := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
    rw [h] at h1
    simp at h1
  · rw [← form1_nbr hnd t]
    exact hE.mem_iff.symm

theorem other_nbr {X : List V} (hX : IsCycleList X) {w a : V} (ha : s(w, a) ∈ cycleEdges X) :
    ∃ b, b ≠ a ∧ ∀ t, s(w, t) ∈ cycleEdges X ↔ t = a ∨ t = b := by
  obtain ⟨y, z, hyz, h⟩ := nbrs hX (mem_of_mem_cycleEdges ha (Sym2.mem_mk_left w a))
  rcases (h a).1 ha with h1 | h1
  · subst h1
    exact ⟨z, hyz.symm, h⟩
  · subst h1
    exact ⟨y, hyz, fun t => (h t).trans or_comm⟩

theorem nbrs_eq {X : List V} (hX : IsCycleList X) {w a b : V} (ha : s(w, a) ∈ cycleEdges X)
    (hb : s(w, b) ∈ cycleEdges X) (hab : a ≠ b) :
    ∀ t, s(w, t) ∈ cycleEdges X ↔ t = a ∨ t = b := by
  obtain ⟨c, -, h⟩ := other_nbr hX ha
  have hbc : b = c := ((h b).1 hb).resolve_left (Ne.symm hab)
  subst hbc
  exact h

/-- If both edges of the cycle `X` at `a` lie in the cycle `Y`, then they are the edges of `Y` at `a`. -/
theorem edge_in {X Y : List V} (hX : IsCycleList X) (hY : IsCycleList Y) {a : V} (ha : a ∈ X)
    (hsub : ∀ t, s(a, t) ∈ cycleEdges X → s(a, t) ∈ cycleEdges Y) {b : V}
    (hb : s(a, b) ∈ cycleEdges Y) : s(a, b) ∈ cycleEdges X := by
  obtain ⟨y, z, hyz, hn⟩ := nbrs hX ha
  have h := nbrs_eq hY (hsub y ((hn y).2 (Or.inl rfl))) (hsub z ((hn z).2 (Or.inr rfl))) hyz
  exact (hn b).2 ((h b).1 hb)

/-- A property that passes along every edge of a cycle holds at all its vertices. -/
theorem path_closed (Q : V → Prop) : ∀ (l : List V) (x0 : V), Q x0 →
    (∀ a b, s(a, b) ∈ pe (x0 :: l) → Q a → Q b) → ∀ x ∈ x0 :: l, Q x := by
  intro l
  induction l with
  | nil =>
    intro x0 h0 _ x hx
    rw [List.mem_singleton] at hx
    rw [hx]
    exact h0
  | cons y l ih =>
    intro x0 h0 hs x hx
    have hy : Q y := hs x0 y (by rw [pe_cons_cons]; exact List.mem_cons_self) h0
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx]
      exact h0
    · exact ih y hy (fun a b hab => hs a b (by rw [pe_cons_cons]; exact List.mem_cons_of_mem _ hab))
        x hx

theorem cycle_closed {X : List V} (Q : V → Prop) {x0 : V} (h0 : x0 ∈ X) (hq : Q x0)
    (hs : ∀ a b, s(a, b) ∈ cycleEdges X → Q a → Q b) : ∀ x ∈ X, Q x := by
  obtain ⟨k, l, hk⟩ := exists_rotate_cons h0
  have hE : (cycleEdges (x0 :: l)).Perm (cycleEdges X) := hk ▸ cycleEdges_rotate X k
  have hP : (x0 :: l).Perm X := hk ▸ List.rotate_perm X k
  intro x hx
  refine path_closed Q l x0 hq (fun a b hab => hs a b (hE.subset ?_)) x (hP.symm.subset hx)
  rw [cycleEdges_cons, show x0 :: (l ++ [x0]) = (x0 :: l) ++ [x0] from rfl, pe_snoc]
  exact List.mem_append_left _ hab

/-! ## Two-cycle decompositions -/

theorem d2_iff {L : Finset (Sym2 V)} {X Y : List V} (h : IsDecomp L [X, Y]) (e : Sym2 V) :
    e ∈ L ↔ e ∈ cycleEdges X ∨ e ∈ cycleEdges Y := by
  constructor
  · intro he
    have := h.cover e he
    rwa [edgesOf_pair, List.mem_append] at this
  · intro he
    apply h.subset
    rwa [edgesOf_pair, List.mem_append]

theorem d2_disj {L : Finset (Sym2 V)} {X Y : List V} (h : IsDecomp L [X, Y]) {e : Sym2 V}
    (h1 : e ∈ cycleEdges X) (h2 : e ∈ cycleEdges Y) : False := by
  have hnd := h.nodup
  rw [edgesOf_pair] at hnd
  exact List.disjoint_of_nodup_append hnd h1 h2

theorem d2_cycX {L : Finset (Sym2 V)} {X Y : List V} (h : IsDecomp L [X, Y]) : IsCycleList X :=
  h.isCycle _ (by simp)

theorem d2_cycY {L : Finset (Sym2 V)} {X Y : List V} (h : IsDecomp L [X, Y]) : IsCycleList Y :=
  h.isCycle _ (by simp)

theorem d2_comm {L : Finset (Sym2 V)} {X Y : List V} (h : IsDecomp L [X, Y]) :
    IsDecomp L [Y, X] := by
  refine h.of_perm (by rw [edgesOf_pair, edgesOf_pair]; exact List.perm_append_comm) ?_
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact d2_cycY h
  · exact d2_cycX h

/-- In a leave that is two edge-disjoint cycles, a vertex on both cycles of one decomposition
(degree 4) is on both cycles of any other. -/
theorem four_edges {L : Finset (Sym2 V)} {X₁ X₂ Y₁ Y₂ : List V} (hX : IsDecomp L [X₁, X₂])
    (hY : IsDecomp L [Y₁, Y₂]) {a : V} (h1 : a ∈ X₁) (h2 : a ∈ X₂) (h3 : a ∉ Y₁) : False := by
  obtain ⟨y₁, z₁, hyz₁, hn₁⟩ := nbrs (d2_cycX hX) h1
  obtain ⟨y₂, z₂, -, hn₂⟩ := nbrs (d2_cycY hX) h2
  have toY : ∀ t, s(a, t) ∈ L → s(a, t) ∈ cycleEdges Y₂ := by
    intro t ht
    rcases (d2_iff hY _).1 ht with h | h
    · exact absurd (mem_of_mem_cycleEdges h (Sym2.mem_mk_left a t)) h3
    · exact h
  have e1 : s(a, y₁) ∈ cycleEdges X₁ := (hn₁ y₁).2 (Or.inl rfl)
  have e2 : s(a, z₁) ∈ cycleEdges X₁ := (hn₁ z₁).2 (Or.inr rfl)
  have e3 : s(a, y₂) ∈ cycleEdges X₂ := (hn₂ y₂).2 (Or.inl rfl)
  have hY2 := nbrs_eq (d2_cycY hY) (toY _ ((d2_iff hX _).2 (Or.inl e1)))
    (toY _ ((d2_iff hX _).2 (Or.inl e2))) hyz₁
  have h4 := (hY2 y₂).1 (toY _ ((d2_iff hX _).2 (Or.inr e3)))
  exact d2_disj hX ((hn₁ y₂).2 h4) e3

/-! ## Replacing a vertex of a cycle -/

/-- Replace the vertex `w` of the cycle `X` by a new vertex `v`: the two edges `wy, wz` at `w`
become `vy, vz`, and all other edges are kept. -/
theorem subst_cycle {X : List V} (hX : IsCycleList X) {v w y z : V} (hw : w ∈ X) (hv : v ∉ X)
    (hy : s(w, y) ∈ cycleEdges X) (hz : s(w, z) ∈ cycleEdges X) (hyz : y ≠ z) :
    ∃ (X' : List V) (R : List (Sym2 V)), IsCycleList X' ∧ X'.length = X.length ∧
      (∀ a, a ∈ X' ↔ Equiv.swap v w a ∈ X) ∧
      (cycleEdges X).Perm (s(w, y) :: s(w, z) :: R) ∧
      (cycleEdges X').Perm (s(v, y) :: s(v, z) :: R) := by
  obtain ⟨y', m, z', hP, hE⟩ := exists_form1 hX hw
  have hnd : (w :: y' :: (m ++ [z'])).Nodup := hP.nodup_iff.2 hX.1
  have hwN : w ∉ y' :: (m ++ [z']) := (List.nodup_cons.1 hnd).1
  have hvN : v ∉ y' :: (m ++ [z']) := fun h => hv (hP.subset (List.mem_cons_of_mem _ h))
  have hvw : v ≠ w := fun h => hv (h ▸ hw)
  have hndv : (v :: y' :: (m ++ [z'])).Nodup := List.nodup_cons.2 ⟨hvN, (List.nodup_cons.1 hnd).2⟩
  have hEw : cycleEdges (w :: y' :: (m ++ [z'])) =
      s(w, y') :: (pe (y' :: (m ++ [z'])) ++ [s(z', w)]) := by
    rw [ce_cc, lastOr_cons_append_single]
  have hEv : cycleEdges (v :: y' :: (m ++ [z'])) =
      s(v, y') :: (pe (y' :: (m ++ [z'])) ++ [s(z', v)]) := by
    rw [ce_cc, lastOr_cons_append_single]
  have hy' := (form1_nbr hnd y).1 (hE.symm.subset hy)
  have hz' := (form1_nbr hnd z).1 (hE.symm.subset hz)
  have key : (y = y' ∧ z = z') ∨ (y = z' ∧ z = y') := by
    rcases hy' with h1 | h1 <;> rcases hz' with h2 | h2
    · exact absurd (h1.trans h2.symm) hyz
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hyz
  have base : (cycleEdges X).Perm (s(w, y') :: s(w, z') :: pe (y' :: (m ++ [z']))) := by
    refine hE.symm.trans ?_
    rw [hEw, Sym2.eq_swap (a := z')]
    exact List.Perm.cons _ (List.perm_append_singleton _ _)
  have base' : (cycleEdges (v :: y' :: (m ++ [z']))).Perm
      (s(v, y') :: s(v, z') :: pe (y' :: (m ++ [z']))) := by
    rw [hEv, Sym2.eq_swap (a := z')]
    exact List.Perm.cons _ (List.perm_append_singleton _ _)
  refine ⟨v :: y' :: (m ++ [z']), pe (y' :: (m ++ [z'])), ⟨hndv, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hP.length_eq]
    rfl
  · intro a
    rw [← hP.mem_iff]
    by_cases hav : a = v
    · rw [hav, Equiv.swap_apply_left]
      exact ⟨fun _ => List.mem_cons_self, fun _ => List.mem_cons_self⟩
    by_cases haw : a = w
    · rw [haw, Equiv.swap_apply_right]
      constructor
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hvw
        · exact absurd h hwN
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact absurd h hvw
        · exact absurd h hvN
    · rw [Equiv.swap_apply_of_ne_of_ne hav haw]
      exact ⟨fun h => List.mem_cons_of_mem _ ((List.mem_cons.1 h).resolve_left hav),
        fun h => List.mem_cons_of_mem _ ((List.mem_cons.1 h).resolve_left haw)⟩
  · rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact base
    · rw [h1, h2]
      exact base.trans (List.Perm.swap _ _ _)
  · rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact base'
    · rw [h1, h2]
      exact base'.trans (List.Perm.swap _ _ _)

theorem mem_swap_iff {X : List V} {c d : V} (hc : c ∈ X) (hd : d ∈ X) (a : V) :
    a ∈ X ↔ Equiv.swap c d a ∈ X := by
  by_cases hac : a = c
  · rw [hac, Equiv.swap_apply_left]
    exact ⟨fun _ => hd, fun _ => hc⟩
  by_cases had : a = d
  · rw [had, Equiv.swap_apply_right]
    exact ⟨fun _ => hc, fun _ => hd⟩
  rw [Equiv.swap_apply_of_ne_of_ne hac had]

/-! ## Edge bookkeeping -/

theorem sym2_ne {a b c d : V} (h1 : a ≠ c) (h2 : b ≠ c) : s(a, b) ≠ s(c, d) := by
  intro h
  rcases Sym2.eq_iff.1 h with ⟨h3, _⟩ | ⟨_, h4⟩
  · exact h1 h3
  · exact h2 h4

theorem mem_formula {L : Finset (Sym2 V)} {a b c d e : Sym2 V} :
    e ∈ (L \ {a, b}) ∪ {c, d} ↔ (e ∈ L ∧ e ≠ a ∧ e ≠ b) ∨ e = c ∨ e = d := by
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
    ne_eq]

/-- If trading two edges `a, b` of `L` for `c, d` keeps the edge count, then `c, d` are new. -/
theorem swap_card {L : Finset (Sym2 V)} {a b c d : Sym2 V} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (h : ((L \ {a, b}) ∪ {c, d}).card = L.card) : c ∉ L ∧ d ∉ L ∧ c ≠ d := by
  have hML : (L \ {a, b}).card + 2 = L.card := by
    have h1 : L = insert a (insert b (L \ {a, b})) := by
      ext e
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, not_or]
      constructor
      · intro he
        by_cases h1 : e = a
        · exact Or.inl h1
        by_cases h2 : e = b
        · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr ⟨he, h1, h2⟩)
      · rintro (h1 | h1 | ⟨he, -, -⟩)
        · rw [h1]; exact ha
        · rw [h1]; exact hb
        · exact he
    have hbM : b ∉ L \ {a, b} := by simp
    have haM : a ∉ insert b (L \ {a, b}) := by simp [hab]
    have e1 := Finset.card_insert_of_notMem haM
    have e2 := Finset.card_insert_of_notMem hbM
    have e3 := congrArg Finset.card h1
    omega
  have hsub : ∀ x y, (x ∈ L \ {a, b} ∨ x = y) → (L \ {a, b}) ∪ {x, y} ⊆ insert y (L \ {a, b}) := by
    intro x y hx e he
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rw [Finset.mem_insert]
    rcases he with he | he | he
    · exact Or.inr he
    · rcases hx with hx | hx
      · exact Or.inr (he ▸ hx)
      · exact Or.inl (he.trans hx)
    · exact Or.inl he
  have hM : ∀ x, x ∈ L → x ≠ a → x ≠ b → x ∈ L \ {a, b} := by
    intro x hx h1 h2
    simp [hx, h1, h2]
  by_contra hcon
  have key : (L \ {a, b}) ∪ {c, d} ⊆ insert d (L \ {a, b}) ∨
      (L \ {a, b}) ∪ {c, d} ⊆ insert c (L \ {a, b}) := by
    by_cases hc : c ∈ L
    · exact Or.inl (hsub c d (Or.inl (hM c hc hca hcb)))
    by_cases hd : d ∈ L
    · right
      rw [Finset.pair_comm c d]
      exact hsub d c (Or.inl (hM d hd hda hdb))
    have hcd : c = d := by
      by_contra hcd
      exact hcon ⟨hc, hd, hcd⟩
    exact Or.inl (hsub c d (Or.inr hcd))
  have hle : ((L \ {a, b}) ∪ {c, d}).card ≤ (L \ {a, b}).card + 1 := by
    rcases key with h1 | h1
    · exact (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
    · exact (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
  omega

theorem leave_card_eq {P P' : List (List V)} (hP : IsPacking (completeEdges V) P)
    (hP' : IsPacking (completeEdges V) P') (h : P'.map List.length = P.map List.length) :
    (leave (completeEdges V) P').card = (leave (completeEdges V) P).card := by
  have h1 := hP.sum_add_card_leave
  have h2 := hP'.sum_add_card_leave
  rw [h] at h2
  omega

theorem perm_aux1 {α : Type*} (a b c : α) (T U : List α) :
    ((a :: T) ++ (b :: c :: U)).Perm (a :: c :: b :: (T ++ U)) := by
  rw [List.cons_append]
  exact List.Perm.cons a (List.perm_middle.trans
    ((List.Perm.cons b List.perm_middle).trans (List.Perm.swap c b _)))

theorem perm_aux2 {α : Type*} (a b c : α) (T U : List α) :
    ((a :: b :: T) ++ (c :: U)).Perm (b :: c :: a :: (T ++ U)) := by
  rw [List.cons_append, List.cons_append]
  exact (List.Perm.swap b a _).trans (List.Perm.cons b
    ((List.Perm.cons a List.perm_middle).trans (List.Perm.swap c a _)))

/-! ## The conclusion of Lemma 3.3 -/

/-- `d ∈ S` (Long): some edge of `A₂` at `d` lies in `B₁`. -/
def InS (A₂ B₁ : List V) (d : V) : Prop :=
  ∃ f, s(d, f) ∈ cycleEdges A₂ ∧ s(d, f) ∈ cycleEdges B₁

/-- Long Lemma 3.3's conclusion for a packing `P` with leave lengths `a₁ a₂ b₁ b₂`; `Sh` is the
set of shared (degree-4) vertices of `A₁, A₂`. -/
def Out33 (P : List (List V)) (a₁ a₂ b₁ b₂ : ℕ) (Sh : V → Prop) : Prop :=
  ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧ P'.map List.length = P.map List.length ∧
    ((∃ D₁ D₂ : List V, IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
        D₁.length = a₁ + 1 ∧ D₂.length + 1 = a₂ ∧
        ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ Sh (σ a))) ∨
      (∃ A₁' A₂' B₁' B₂' : List V, IsDecomp (leave (completeEdges V) P') [A₁', A₂'] ∧
        IsDecomp (leave (completeEdges V) P') [B₁', B₂'] ∧
        A₁'.length = a₁ ∧ A₂'.length = a₂ ∧ B₁'.length = b₁ + 1 ∧ B₂'.length + 1 = b₂ ∧
        ¬ (((cycleEdges A₁').toFinset = (cycleEdges B₁').toFinset ∧
              (cycleEdges A₂').toFinset = (cycleEdges B₂').toFinset) ∨
            ((cycleEdges A₁').toFinset = (cycleEdges B₂').toFinset ∧
              (cycleEdges A₂').toFinset = (cycleEdges B₁').toFinset)) ∧
        ∃ σ : Equiv.Perm V, ∀ a, (a ∈ A₁' ∧ a ∈ A₂' ↔ Sh (σ a))))

theorem Out33.lift {P P' : List (List V)} {a₁ a₂ b₁ b₂ : ℕ} {Sh Sh' : V → Prop}
    (τ : Equiv.Perm V) (h : Out33 P' a₁ a₂ b₁ b₂ Sh')
    (hlen : P'.map List.length = P.map List.length) (hSh : ∀ a, Sh' a ↔ Sh (τ a)) :
    Out33 P a₁ a₂ b₁ b₂ Sh := by
  obtain ⟨Q, hQ, hQl, h⟩ := h
  refine ⟨Q, hQ, hQl.trans hlen, ?_⟩
  rcases h with ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩ |
      ⟨A₁', A₂', B₁', B₂', hA, hB, h1, h2, h3, h4, hne, σ, hσ⟩
  · exact Or.inl ⟨D₁, D₂, hD, h1, h2, σ.trans τ, fun a => (hσ a).trans (hSh _)⟩
  · exact Or.inr ⟨A₁', A₂', B₁', B₂', hA, hB, h1, h2, h3, h4, hne, σ.trans τ,
      fun a => (hσ a).trans (hSh _)⟩

/-! ## Case 1 -/

/-- Case 1, outcome (ii) of Lemma 3.2, with `y` the neighbour of `d` on both `A₁` and `B₁`. -/
theorem case1_ii {P P' : List (List V)} (hP' : IsPacking (completeEdges V) P')
    (hlen : P'.map List.length = P.map List.length) {A₁ A₂ B₁ B₂ : List V}
    (hA : IsDecomp (leave (completeEdges V) P) [A₁, A₂])
    (hB : IsDecomp (leave (completeEdges V) P) [B₁, B₂])
    (hlt : B₁.length + 1 < A₂.length) {c d e y z : V}
    (hc : c ∉ B₁) (hcA₁ : c ∉ A₁) (hcA₂ : c ∈ A₂) (hdA₁ : d ∈ A₁) (hdA₂ : d ∈ A₂)
    (hdcB₂ : s(d, c) ∈ cycleEdges B₂) (hdeB : s(d, e) ∈ cycleEdges B₁)
    (hnA₂ : ∀ t, s(d, t) ∈ cycleEdges A₂ ↔ t = c ∨ t = e)
    (hnA₁ : ∀ t, s(d, t) ∈ cycleEdges A₁ ↔ t = y ∨ t = z) (hyz : y ≠ z)
    (hdyB : s(d, y) ∈ cycleEdges B₁)
    (hcyL : s(c, y) ∉ leave (completeEdges V) P) (hczL : s(c, z) ∉ leave (completeEdges V) P)
    (hcyz : s(c, y) ≠ s(c, z))
    (hL' : leave (completeEdges V) P' =
      (leave (completeEdges V) P \ {s(d, y), s(d, z)}) ∪ {s(c, y), s(c, z)}) :
    Out33 P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) := by
  have hA₁c := d2_cycX hA
  have hA₂c := d2_cycY hA
  have hB₁c := d2_cycX hB
  have hB₂c := d2_cycY hB
  have hy : s(d, y) ∈ cycleEdges A₁ := (hnA₁ y).2 (Or.inl rfl)
  have hz : s(d, z) ∈ cycleEdges A₁ := (hnA₁ z).2 (Or.inr rfl)
  have hLmem : ∀ e', e' ∈ leave (completeEdges V) P' ↔
      (e' ∈ leave (completeEdges V) P ∧ e' ≠ s(d, y) ∧ e' ≠ s(d, z)) ∨
        e' = s(c, y) ∨ e' = s(c, z) := fun e' => by
    rw [hL']
    exact mem_formula
  -- `A₁' = A₁` with `d` replaced by `c`
  obtain ⟨A₁', R₁, hA₁'c, hA₁'l, hA₁'m, hR₁, hR₁'⟩ := subst_cycle hA₁c hdA₁ hcA₁ hy hz hyz
  have hAd : IsDecomp (leave (completeEdges V) P') [A₁', A₂] := by
    refine isDecomp_swap (R := R₁ ++ cycleEdges A₂) hA ?_ ?_ ?_ hcyL hczL hcyz hLmem
    · rw [edgesOf_pair]
      exact hR₁.append_right _
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hA₁'c
      · exact hA₂c
    · rw [edgesOf_pair]
      exact hR₁'.append_right _
  -- `B₂ = c, d, z, ...`; `B₂' = c, z, ...`
  have hcdB₂ : s(c, d) ∈ cycleEdges B₂ := by
    rw [Sym2.eq_swap]
    exact hdcB₂
  obtain ⟨x, r, hP2, hE2⟩ := exists_form2 hB₂c hcdB₂
  have hnd2 : (c :: d :: x :: r).Nodup := hP2.nodup_iff.2 hB₂c.1
  have hEB2x : cycleEdges (c :: d :: x :: r) = s(d, c) :: s(d, x) :: pe (x :: (r ++ [c])) := by
    simp only [cycleEdges_cons, List.cons_append, pe_cons_cons, Sym2.eq_swap (a := d) (b := c)]
  have hdxB₂ : s(d, x) ∈ cycleEdges B₂ :=
    hE2.subset (by rw [hEB2x]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hxc : x ≠ c := by
    intro h
    apply (List.nodup_cons.1 hnd2).1
    rw [h]
    simp
  have hxz : x = z := by
    rcases (d2_iff hA _).1 ((d2_iff hB _).2 (Or.inr hdxB₂)) with h | h
    · rcases (hnA₁ x).1 h with h' | h'
      · rw [h'] at hdxB₂
        exact absurd hdxB₂ (fun h'' => d2_disj hB hdyB h'')
      · exact h'
    · rcases (hnA₂ x).1 h with h' | h'
      · exact absurd h' hxc
      · rw [h'] at hdxB₂
        exact absurd hdxB₂ (fun h'' => d2_disj hB hdeB h'')
  subst x
  have hr : r ≠ [] := by
    rintro rfl
    apply hczL
    refine (d2_iff hB _).2 (Or.inr (hE2.subset ?_))
    simp only [cycleEdges_cons, List.cons_append, List.nil_append, pe_cons_cons, pe_single]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.2 Sym2.eq_swap))
  have hB₂'c : IsCycleList (c :: z :: r) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨hc1, hnd1⟩ := List.nodup_cons.1 hnd2
      exact List.nodup_cons.2 ⟨fun h => hc1 (List.mem_cons_of_mem _ h), (List.nodup_cons.1 hnd1).2⟩
    · obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hr
      simp
  have hEB2' : cycleEdges (c :: z :: r) = s(c, z) :: pe (z :: (r ++ [c])) := by
    simp only [cycleEdges_cons, List.cons_append, pe_cons_cons]
  -- `B₁ = d, y, ...`; `B₁' = d, c, y, ...`
  obtain ⟨x₁, r₁, hP1, hE1⟩ := exists_form2 hB₁c hdyB
  have hnd1 : (d :: y :: x₁ :: r₁).Nodup := hP1.nodup_iff.2 hB₁c.1
  have hcB : c ∉ d :: y :: x₁ :: r₁ := fun h => hc (hP1.subset h)
  have hB₁'c : IsCycleList (d :: c :: y :: x₁ :: r₁) :=
    ⟨(List.Perm.swap c d _).nodup_iff.2 (List.nodup_cons.2 ⟨hcB, hnd1⟩), by simp⟩
  have hEB1 : cycleEdges (d :: y :: x₁ :: r₁) = s(d, y) :: pe (y :: x₁ :: (r₁ ++ [d])) := by
    simp only [cycleEdges_cons, List.cons_append, pe_cons_cons]
  have hEB1' : cycleEdges (d :: c :: y :: x₁ :: r₁) =
      s(d, c) :: s(c, y) :: pe (y :: x₁ :: (r₁ ++ [d])) := by
    simp only [cycleEdges_cons, List.cons_append, pe_cons_cons]
  have hBd : IsDecomp (leave (completeEdges V) P') [d :: c :: y :: x₁ :: r₁, c :: z :: r] := by
    refine isDecomp_swap
      (R := s(d, c) :: (pe (y :: x₁ :: (r₁ ++ [d])) ++ pe (z :: (r ++ [c])))) hB ?_ ?_ ?_
      hcyL hczL hcyz hLmem
    · rw [edgesOf_pair]
      refine (hE1.symm.append hE2.symm).trans ?_
      rw [hEB1, hEB2x]
      exact perm_aux1 _ _ _ _ _
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hB₁'c
      · exact hB₂'c
    · rw [edgesOf_pair, hEB1', hEB2']
      exact perm_aux2 _ _ _ _ _
  refine ⟨P', hP', hlen, Or.inr ⟨A₁', A₂, d :: c :: y :: x₁ :: r₁, c :: z :: r, hAd, hBd, hA₁'l,
    rfl, ?_, ?_, ?_, Equiv.swap c d, fun a => and_congr (hA₁'m a) (mem_swap_iff hcA₂ hdA₂ a)⟩⟩
  · rw [← hP1.length_eq]
    simp
  · rw [← hP2.length_eq]
    simp
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · have hm : s(d, c) ∈ (cycleEdges (d :: c :: y :: x₁ :: r₁)).toFinset :=
        List.mem_toFinset.2 (by rw [hEB1']; exact List.mem_cons_self)
      rw [← h1, List.mem_toFinset] at hm
      have h5 := (hA₁'m d).1 (mem_of_mem_cycleEdges hm (Sym2.mem_mk_left d c))
      rw [Equiv.swap_apply_right] at h5
      exact hcA₁ h5
    · have h3 := congrArg Finset.card h2
      rw [List.toFinset_card_of_nodup (nodup_cycleEdges hA₂c),
        List.toFinset_card_of_nodup (nodup_cycleEdges hB₁'c), length_cycleEdges,
        length_cycleEdges] at h3
      have h4 := hP1.length_eq
      simp only [List.length_cons] at h3 h4
      omega

/-- **Case 1** (Long, page 931): an edge `cd` of `A₂` with `c ∉ B₁` and `d ∈ S`. -/
theorem case1 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {A₁ A₂ B₁ B₂ : List V}
    (hA : IsDecomp (leave (completeEdges V) P) [A₁, A₂])
    (hB : IsDecomp (leave (completeEdges V) P) [B₁, B₂])
    (hlt : B₁.length + 1 < A₂.length) {c d : V} (hcd : s(c, d) ∈ cycleEdges A₂) (hc : c ∉ B₁)
    (hd : InS A₂ B₁ d) :
    Out33 P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) := by
  obtain ⟨e, hdeA, hdeB⟩ := hd
  have hA₁c := d2_cycX hA
  have hA₂c := d2_cycY hA
  have hB₁c := d2_cycX hB
  have hcA₂ : c ∈ A₂ := mem_of_mem_cycleEdges hcd (Sym2.mem_mk_left c d)
  have hdA₂ : d ∈ A₂ := mem_of_mem_cycleEdges hcd (Sym2.mem_mk_right c d)
  have hcA₁ : c ∉ A₁ := fun h => four_edges hA hB h hcA₂ hc
  have hdcA : s(d, c) ∈ cycleEdges A₂ := by
    rw [Sym2.eq_swap]
    exact hcd
  have hdcB : s(d, c) ∉ cycleEdges B₁ := fun h =>
    hc (mem_of_mem_cycleEdges h (Sym2.mem_mk_right d c))
  have hdcB₂ : s(d, c) ∈ cycleEdges B₂ :=
    ((d2_iff hB _).1 ((d2_iff hA _).2 (Or.inr hdcA))).resolve_left hdcB
  have hdB₁ : d ∈ B₁ := mem_of_mem_cycleEdges hdeB (Sym2.mem_mk_left d e)
  have hdB₂ : d ∈ B₂ := mem_of_mem_cycleEdges hdcB₂ (Sym2.mem_mk_left d c)
  have hdA₁ : d ∈ A₁ := by
    by_contra h
    exact four_edges hB hA hdB₁ hdB₂ h
  have hec : e ≠ c := by
    rintro rfl
    exact hdcB hdeB
  have hnA₂ := nbrs_eq hA₂c hdcA hdeA (Ne.symm hec)
  obtain ⟨y, z, hyz, hy, hz, P', hP', hlen, hout⟩ := long_lemma_3_2 hP hA hcd hcA₁ hdA₁
  rcases hout with ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩ | hL'
  · exact ⟨P', hP', hlen, Or.inl ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩⟩
  have hnA₁ := nbrs_eq hA₁c hy hz hyz
  have hcd' : c ≠ d := fun h => hcA₁ (h ▸ hdA₁)
  have hyd : y ≠ d := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hy (Sym2.mk_isDiag_iff.2 h.symm)
  have hzd : z ≠ d := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hz (Sym2.mk_isDiag_iff.2 h.symm)
  obtain ⟨hcyL, hczL, hcyz⟩ := swap_card ((d2_iff hA _).2 (Or.inl hy))
    ((d2_iff hA _).2 (Or.inl hz)) (fun h => hyz (Sym2.congr_right.1 h))
    (sym2_ne hcd' hyd) (sym2_ne hcd' hyd) (sym2_ne hcd' hzd) (sym2_ne hcd' hzd)
    (by rw [← hL']; exact leave_card_eq hP hP' hlen)
  -- the other `B₁`-neighbour `g` of `d` is an `A₁`-neighbour
  obtain ⟨g, hge, hnB₁⟩ := other_nbr hB₁c hdeB
  have hgB : s(d, g) ∈ cycleEdges B₁ := (hnB₁ g).2 (Or.inr rfl)
  have hgA : s(d, g) ∈ cycleEdges A₁ := by
    rcases (d2_iff hA _).1 ((d2_iff hB _).2 (Or.inl hgB)) with h | h
    · exact h
    · exfalso
      rcases (hnA₂ g).1 h with h' | h'
      · rw [h'] at hgB
        exact hdcB hgB
      · exact hge h'
  rcases (hnA₁ g).1 hgA with h | h
  · rw [h] at hgB
    exact case1_ii hP' hlen hA hB hlt hc hcA₁ hcA₂ hdA₁ hdA₂ hdcB₂ hdeB hnA₂ hnA₁ hyz hgB
      hcyL hczL hcyz hL'
  · rw [h] at hgB
    refine case1_ii hP' hlen hA hB hlt hc hcA₁ hcA₂ hdA₁ hdA₂ hdcB₂ hdeB hnA₂
      (fun t => (hnA₁ t).trans or_comm) hyz.symm hgB hczL hcyL hcyz.symm ?_
    rw [hL', Finset.pair_comm (s(d, y)), Finset.pair_comm (s(c, y))]

/-! ## Case 2: one step of the walk -/

/-- **Case 2, one step** (Long, page 931): an edge `vw` of `A₂` with `v ∉ B₁`, `w ∈ B₁`, `w ∉ S`.
Lemma 3.2 at `(v, w)` either finishes (outcome (i)), or replaces `w` by `v` in `A₁` and in `B₁`
(`A₁†`, `B₁†`), keeping `A₂`, `B₂` and which `A₂`-edges lie in `B₁`. -/
theorem case2 {P : List (List V)} (hP : IsPacking (completeEdges V) P) {A₁ A₂ B₁ B₂ : List V}
    (hA : IsDecomp (leave (completeEdges V) P) [A₁, A₂])
    (hB : IsDecomp (leave (completeEdges V) P) [B₁, B₂]) {v w : V}
    (hvw : s(v, w) ∈ cycleEdges A₂) (hv : v ∉ B₁) (hw : w ∈ B₁) (hwS : ¬ InS A₂ B₁ w) :
    Out33 P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) ∨
    ∃ (P₁ : List (List V)) (A₁' B₁' : List V), IsPacking (completeEdges V) P₁ ∧
      P₁.map List.length = P.map List.length ∧
      IsDecomp (leave (completeEdges V) P₁) [A₁', A₂] ∧
      IsDecomp (leave (completeEdges V) P₁) [B₁', B₂] ∧
      A₁'.length = A₁.length ∧ B₁'.length = B₁.length ∧ w ∉ B₁' ∧
      (∀ e ∈ cycleEdges A₂, e ∈ cycleEdges B₁' ↔ e ∈ cycleEdges B₁) ∧
      ∀ a, (a ∈ A₁' ∧ a ∈ A₂ ↔ Equiv.swap v w a ∈ A₁ ∧ Equiv.swap v w a ∈ A₂) := by
  have hA₁c := d2_cycX hA
  have hA₂c := d2_cycY hA
  have hB₁c := d2_cycX hB
  have hvA₂ : v ∈ A₂ := mem_of_mem_cycleEdges hvw (Sym2.mem_mk_left v w)
  have hwA₂ : w ∈ A₂ := mem_of_mem_cycleEdges hvw (Sym2.mem_mk_right v w)
  have hvA₁ : v ∉ A₁ := fun h => four_edges hA hB h hvA₂ hv
  have hvwB : s(v, w) ∉ cycleEdges B₁ := fun h =>
    hv (mem_of_mem_cycleEdges h (Sym2.mem_mk_left v w))
  have hvwB₂ : s(v, w) ∈ cycleEdges B₂ :=
    ((d2_iff hB _).1 ((d2_iff hA _).2 (Or.inr hvw))).resolve_left hvwB
  have hwB₂ : w ∈ B₂ := mem_of_mem_cycleEdges hvwB₂ (Sym2.mem_mk_right v w)
  have hwA₁ : w ∈ A₁ := by
    by_contra h
    exact four_edges hB hA hw hwB₂ h
  obtain ⟨y, z, hyz, hy, hz, P', hP', hlen, hout⟩ := long_lemma_3_2 hP hA hvw hvA₁ hwA₁
  rcases hout with ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩ | hL'
  · exact Or.inl ⟨P', hP', hlen, Or.inl ⟨D₁, D₂, hD, h1, h2, σ, hσ⟩⟩
  have hvw' : v ≠ w := fun h => hvA₁ (h ▸ hwA₁)
  have hyw : y ≠ w := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hy (Sym2.mk_isDiag_iff.2 h.symm)
  have hzw : z ≠ w := fun h =>
    not_isDiag_of_mem_cycleEdges hA₁c hz (Sym2.mk_isDiag_iff.2 h.symm)
  obtain ⟨hvyL, hvzL, hvyz⟩ := swap_card ((d2_iff hA _).2 (Or.inl hy))
    ((d2_iff hA _).2 (Or.inl hz)) (fun h => hyz (Sym2.congr_right.1 h))
    (sym2_ne hvw' hyw) (sym2_ne hvw' hyw) (sym2_ne hvw' hzw) (sym2_ne hvw' hzw)
    (by rw [← hL']; exact leave_card_eq hP hP' hlen)
  -- the `B₁`-edges at `w` are its `A₁`-edges
  have hsub : ∀ t, s(w, t) ∈ cycleEdges B₁ → s(w, t) ∈ cycleEdges A₁ := by
    intro t ht
    rcases (d2_iff hA _).1 ((d2_iff hB _).2 (Or.inl ht)) with h | h
    · exact h
    · exact absurd ⟨t, h, ht⟩ hwS
  have hyB := edge_in hB₁c hA₁c hw hsub hy
  have hzB := edge_in hB₁c hA₁c hw hsub hz
  obtain ⟨A₁', R₁, hA₁'c, hA₁'l, hA₁'m, hR₁, hR₁'⟩ := subst_cycle hA₁c hwA₁ hvA₁ hy hz hyz
  obtain ⟨B₁', R₂, hB₁'c, hB₁'l, hB₁'m, hR₂, hR₂'⟩ := subst_cycle hB₁c hw hv hyB hzB hyz
  have hLmem : ∀ e', e' ∈ leave (completeEdges V) P' ↔
      (e' ∈ leave (completeEdges V) P ∧ e' ≠ s(w, y) ∧ e' ≠ s(w, z)) ∨
        e' = s(v, y) ∨ e' = s(v, z) := fun e' => by
    rw [hL']
    exact mem_formula
  refine Or.inr ⟨P', A₁', B₁', hP', hlen, ?_, ?_, hA₁'l, hB₁'l, ?_, ?_,
    fun a => and_congr (hA₁'m a) (mem_swap_iff hvA₂ hwA₂ a)⟩
  · refine isDecomp_swap (R := R₁ ++ cycleEdges A₂) hA ?_ ?_ ?_ hvyL hvzL hvyz hLmem
    · rw [edgesOf_pair]
      exact hR₁.append_right _
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hA₁'c
      · exact hA₂c
    · rw [edgesOf_pair]
      exact hR₁'.append_right _
  · refine isDecomp_swap (R := R₂ ++ cycleEdges B₂) hB ?_ ?_ ?_ hvyL hvzL hvyz hLmem
    · rw [edgesOf_pair]
      exact hR₂.append_right _
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hB₁'c
      · exact d2_cycY hB
    · rw [edgesOf_pair]
      exact hR₂'.append_right _
  · intro h
    have h5 := (hB₁'m w).1 h
    rw [Equiv.swap_apply_right] at h5
    exact hv h5
  · intro e he
    have heL : e ∈ leave (completeEdges V) P := (d2_iff hA _).2 (Or.inr he)
    have h1 : e ≠ s(w, y) := fun h => d2_disj hA (by rw [h]; exact hy) he
    have h2 : e ≠ s(w, z) := fun h => d2_disj hA (by rw [h]; exact hz) he
    have h3 : e ≠ s(v, y) := fun h => hvyL (h ▸ heL)
    have h4 : e ≠ s(v, z) := fun h => hvzL (h ▸ heL)
    rw [hR₂'.mem_iff, hR₂.mem_iff]
    simp only [List.mem_cons, h1, h2, h3, h4, false_or]

/-! ## The walk along `A₂` -/

/-- Walk along the path `v, M, d` of `A₂`, from `v ∉ B₁` to `d ∈ S`. -/
theorem walk {A₂ : List V} {d : V} (M : List V) :
    ∀ (P : List (List V)) (A₁ B₁ B₂ : List V) (v : V),
      IsPacking (completeEdges V) P → IsDecomp (leave (completeEdges V) P) [A₁, A₂] →
      IsDecomp (leave (completeEdges V) P) [B₁, B₂] → B₁.length + 1 < A₂.length → v ∉ B₁ →
      (∀ e ∈ pe (v :: (M ++ [d])), e ∈ cycleEdges A₂) → InS A₂ B₁ d →
      Out33 P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂) := by
  induction M with
  | nil =>
    intro P A₁ B₁ B₂ v hP hA hB hlt hv hpath hd
    exact case1 hP hA hB hlt (hpath _ (by simp)) hv hd
  | cons w M ih =>
    intro P A₁ B₁ B₂ v hP hA hB hlt hv hpath hd
    have hvw : s(v, w) ∈ cycleEdges A₂ := hpath _ (by simp)
    have hpath' : ∀ e ∈ pe (w :: (M ++ [d])), e ∈ cycleEdges A₂ := fun e he =>
      hpath e (by rw [List.cons_append, pe_cons_cons]; exact List.mem_cons_of_mem _ he)
    by_cases hS : InS A₂ B₁ w
    · exact case1 hP hA hB hlt hvw hv hS
    by_cases hw : w ∈ B₁
    · rcases case2 hP hA hB hvw hv hw hS with h |
          ⟨P₁, A₁', B₁', hP₁, hlen, hA', hB', hl1, hl2, hwB, hinv, hsh⟩
      · exact h
      · have hd' : InS A₂ B₁' d := by
          obtain ⟨f, hf1, hf2⟩ := hd
          exact ⟨f, hf1, (hinv _ hf1).2 hf2⟩
        have h := ih P₁ A₁' B₁' B₂ w hP₁ hA' hB' (by rw [hl2]; exact hlt) hwB hpath' hd'
        rw [hl1, hl2] at h
        exact h.lift (Equiv.swap v w) hlen hsh
    · exact ih P A₁ B₁ B₂ w hP hA hB hlt hw hpath' hd

end L33

open L33 in
/-- **Long Lemma 3.3** (Bryant–Horsley 2009, page 930), `n` odd (cycle packings, no 1-factor).
`P` is an `(M)*`-packing of `K_V` whose leave `L` has two distinct decompositions `{A₁, A₂}`
and `{B₁, B₂}` (as unordered pairs of edge sets) with `b₁ < a₂`. Then some `(M)*`-packing `P'`
(same cycle lengths, same order) has a leave `L'` with
(i) `L' = D₁ ∪ D₂`, an `(a₁+1)`-cycle and an `(a₂−1)`-cycle whose shared (degree-4) vertices are
the image of those of `A₁, A₂` under a permutation `σ` (same degree sequence); or
(ii) two distinct decompositions `{A₁', A₂'}` (lengths `a₁, a₂`, shared vertices the `σ`-image
of those of `A₁, A₂`: same degree sequence) and `{B₁', B₂'}` (lengths `b₁+1, b₂−1`). -/
theorem long_lemma_3_3 {P : List (List V)} (hP : IsPacking (completeEdges V) P)
    {A₁ A₂ B₁ B₂ : List V} (hA : IsDecomp (leave (completeEdges V) P) [A₁, A₂])
    (hB : IsDecomp (leave (completeEdges V) P) [B₁, B₂]) (hlt : B₁.length < A₂.length)
    (hne : ¬ (((cycleEdges A₁).toFinset = (cycleEdges B₁).toFinset ∧
              (cycleEdges A₂).toFinset = (cycleEdges B₂).toFinset) ∨
            ((cycleEdges A₁).toFinset = (cycleEdges B₂).toFinset ∧
              (cycleEdges A₂).toFinset = (cycleEdges B₁).toFinset))) :
    ∃ P' : List (List V), IsPacking (completeEdges V) P' ∧
      P'.map List.length = P.map List.length ∧
      ((∃ D₁ D₂ : List V, IsDecomp (leave (completeEdges V) P') [D₁, D₂] ∧
          D₁.length = A₁.length + 1 ∧ D₂.length + 1 = A₂.length ∧
          ∃ σ : Equiv.Perm V, ∀ a, (a ∈ D₁ ∧ a ∈ D₂ ↔ σ a ∈ A₁ ∧ σ a ∈ A₂)) ∨
        (∃ A₁' A₂' B₁' B₂' : List V, IsDecomp (leave (completeEdges V) P') [A₁', A₂'] ∧
          IsDecomp (leave (completeEdges V) P') [B₁', B₂'] ∧
          A₁'.length = A₁.length ∧ A₂'.length = A₂.length ∧
          B₁'.length = B₁.length + 1 ∧ B₂'.length + 1 = B₂.length ∧
          ¬ (((cycleEdges A₁').toFinset = (cycleEdges B₁').toFinset ∧
                (cycleEdges A₂').toFinset = (cycleEdges B₂').toFinset) ∨
              ((cycleEdges A₁').toFinset = (cycleEdges B₂').toFinset ∧
                (cycleEdges A₂').toFinset = (cycleEdges B₁').toFinset)) ∧
          ∃ σ : Equiv.Perm V, ∀ a, (a ∈ A₁' ∧ a ∈ A₂' ↔ σ a ∈ A₁ ∧ σ a ∈ A₂))) := by
  show Out33 P A₁.length A₂.length B₁.length B₂.length (fun a => a ∈ A₁ ∧ a ∈ A₂)
  have hA₁c := d2_cycX hA
  have hA₂c := d2_cycY hA
  have hB₁c := d2_cycX hB
  have hB₂c := d2_cycY hB
  have hsum : A₁.length + A₂.length = B₁.length + B₂.length := by
    have h1 := hA.sum_length
    have h2 := hB.sum_length
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2
    omega
  -- Long's edge case `b₁ + 1 = a₂`: `{B₂, B₁}` is already outcome (i)
  by_cases heq : B₁.length + 1 = A₂.length
  · refine ⟨P, hP, rfl, Or.inl ⟨B₂, B₁, d2_comm hB, by omega, by omega, Equiv.refl V,
      fun a => ?_⟩⟩
    show a ∈ B₂ ∧ a ∈ B₁ ↔ a ∈ A₁ ∧ a ∈ A₂
    constructor
    · rintro ⟨h2, h1⟩
      exact ⟨Classical.byContradiction fun h => four_edges hB hA h1 h2 h,
        Classical.byContradiction fun h => four_edges hB (d2_comm hA) h1 h2 h⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Classical.byContradiction fun h => four_edges hA (d2_comm hB) h1 h2 h,
        Classical.byContradiction fun h => four_edges hA hB h1 h2 h⟩
  have hlt' : B₁.length + 1 < A₂.length := by omega
  -- a vertex `v₀ ∈ A₂ \ B₁` (`b₁ < a₂`)
  obtain ⟨v₀, hv₀A, hv₀B⟩ : ∃ v₀ ∈ A₂, v₀ ∉ B₁ := by
    by_contra h
    push_neg at h
    have hs : A₂.toFinset ⊆ B₁.toFinset := fun x hx =>
      List.mem_toFinset.2 (h x (List.mem_toFinset.1 hx))
    have hc := Finset.card_le_card hs
    rw [List.toFinset_card_of_nodup hA₂c.1, List.toFinset_card_of_nodup hB₁c.1] at hc
    omega
  -- `S` is non-empty: otherwise `A₂ = B₂` and `A₁ = B₁`
  obtain ⟨d, f, hdfA, hdfB⟩ : ∃ d f, s(d, f) ∈ cycleEdges A₂ ∧ s(d, f) ∈ cycleEdges B₁ := by
    by_contra hno
    push_neg at hno
    have hAB : ∀ a b, s(a, b) ∈ cycleEdges A₂ → s(a, b) ∈ cycleEdges B₂ := fun a b h =>
      ((d2_iff hB _).1 ((d2_iff hA _).2 (Or.inr h))).resolve_left (hno a b h)
    have hv₀B₂ : v₀ ∈ B₂ := by
      obtain ⟨y, z, -, hn⟩ := nbrs hA₂c hv₀A
      exact mem_of_mem_cycleEdges (hAB _ _ ((hn y).2 (Or.inl rfl))) (Sym2.mem_mk_left v₀ y)
    have hcl : ∀ x ∈ B₂, x ∈ A₂ := cycle_closed (fun x => x ∈ A₂) hv₀B₂ hv₀A
      (fun a b hab ha => mem_of_mem_cycleEdges
        (edge_in hA₂c hB₂c ha (fun t ht => hAB a t ht) hab) (Sym2.mem_mk_right a b))
    have hBA : ∀ a b, s(a, b) ∈ cycleEdges B₂ → s(a, b) ∈ cycleEdges A₂ := fun a b hab =>
      edge_in hA₂c hB₂c (hcl a (mem_of_mem_cycleEdges hab (Sym2.mem_mk_left a b)))
        (fun t ht => hAB a t ht) hab
    have h2 : (cycleEdges A₂).toFinset = (cycleEdges B₂).toFinset := by
      ext e
      simp only [List.mem_toFinset]
      exact Sym2.ind (f := fun e => (e ∈ cycleEdges A₂ ↔ e ∈ cycleEdges B₂))
        (fun a b => ⟨hAB a b, hBA a b⟩) e
    have h1 : (cycleEdges A₁).toFinset = (cycleEdges B₁).toFinset := by
      ext e
      simp only [List.mem_toFinset]
      have hA2B2 : e ∈ cycleEdges A₂ ↔ e ∈ cycleEdges B₂ := by
        rw [← List.mem_toFinset, h2, List.mem_toFinset]
      constructor
      · intro he
        rcases (d2_iff hB e).1 ((d2_iff hA e).2 (Or.inl he)) with h | h
        · exact h
        · exact absurd (hA2B2.2 h) (fun h' => d2_disj hA he h')
      · intro he
        rcases (d2_iff hA e).1 ((d2_iff hB e).2 (Or.inl he)) with h | h
        · exact h
        · exact absurd (hA2B2.1 h) (fun h' => d2_disj hB he h')
    exact hne (Or.inl ⟨h1, h2⟩)
  have hdA : d ∈ A₂ := mem_of_mem_cycleEdges hdfA (Sym2.mem_mk_left d f)
  have hdB : d ∈ B₁ := mem_of_mem_cycleEdges hdfB (Sym2.mem_mk_left d f)
  -- read `A₂` from `v₀`: `v₀, M, d, N`
  obtain ⟨k, T, hk⟩ := exists_rotate_cons hv₀A
  have hPA : (v₀ :: T).Perm A₂ := hk ▸ List.rotate_perm A₂ k
  have hEA : (cycleEdges (v₀ :: T)).Perm (cycleEdges A₂) := hk ▸ cycleEdges_rotate A₂ k
  have hdT : d ∈ T := by
    rcases List.mem_cons.1 (hPA.symm.subset hdA) with h | h
    · rw [h] at hdB
      exact absurd hdB hv₀B
    · exact h
  obtain ⟨M, N, rfl⟩ := List.append_of_mem hdT
  have hA' : IsDecomp (leave (completeEdges V) P) [A₁, v₀ :: (M ++ d :: N)] := by
    refine hA.of_perm ?_ ?_
    · rw [edgesOf_pair, edgesOf_pair]
      exact (List.Perm.refl _).append hEA
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hA₁c
      · exact ⟨hPA.nodup_iff.2 hA₂c.1, hPA.length_eq ▸ hA₂c.2⟩
  have hpath : ∀ e ∈ pe (v₀ :: (M ++ [d])), e ∈ cycleEdges (v₀ :: (M ++ d :: N)) := by
    intro e he
    rw [cycleEdges_cons, show v₀ :: (M ++ d :: N ++ [v₀]) = (v₀ :: M) ++ d :: (N ++ [v₀]) by simp,
      pe_append]
    exact List.mem_append_left _ he
  have hd : InS (v₀ :: (M ++ d :: N)) B₁ d := ⟨f, hEA.symm.subset hdfA, hdfB⟩
  have hlt'' : B₁.length + 1 < (v₀ :: (M ++ d :: N)).length := by
    rw [hPA.length_eq]
    exact hlt'
  have h := walk M P A₁ B₁ B₂ v₀ hP hA' hB hlt'' hv₀B hpath hd
  rw [hPA.length_eq] at h
  exact h.lift (Equiv.refl V) rfl (fun a => and_congr Iff.rfl hPA.mem_iff)

end LongL33

end Alspach
