module

public import Alspach.EvR31
public import Alspach.IndHyp

@[expose] public section

/-!
# O3K, part 1: parity-generic switching primitives (V §5.3)

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, Lemmas 33-36. V's packings of `K_n` are cycle
packings (`n` odd) or a perfect matching plus cycles (`n` even). Both are handled at once here:
a packing in form `b : Bool` is a 1-factor `F` (`FK b F`: `F = ∅` for `b = false`, a 1-factor
for `b = true`) and a cycle packing `P` of `K_V - F` (`Pk b F P`); its leave is `evenLeave F P`.

Generic primitives, each a short dispatch to the odd and even base lemmas:
* `sw`: V Lemma 24 (the `(α, β)`-switch; `exists_switch`, `exists_switch_even`);
* `a214`: V Lemma 26 (Asym 2.14; `OD4.asym_2_14`, `EvR.even_2_14`), with `≥ 2` components;
* `case1G`: Asym 3.1 Case 1 (three vertex-disjoint cycles; `A31.case1`, `EvR.case1E`);
* `fin1`, `fin2`: a leave that is one cycle, or two edge-disjoint cycles, completes the packing;
* `new_leave`: a leave contained in `cycs Xs` with `|edgesOf Xs| ≤ |L|` equals it.
Cycle-shape helpers: `mem_cyc_tri'` (a triangle's edges are the pairs of its vertices),
`tri_norm`, `cyc_adj` (a cycle written from an edge `v w` as `v :: w :: (m ++ [c'])`),
`switched_edge` (V Lemma 24's last dot point: an edge of a switched cycle is an old edge or the
`π`-image of one).
-/

namespace Alspach

namespace O3K

open Finset

section Generic

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The 1-factor of a packing: empty in the odd form (`false`), a 1-factor in the even form. -/
def FK : Bool → Finset (Sym2 V) → Prop
  | false, F => F = ∅
  | true, F => IsOneFactor F

/-- A packing of `K_V` in form `b`: `F` with `FK b F`, and cycles `P` packing `K_V - F`. -/
def Pk (b : Bool) (F : Finset (Sym2 V)) (P : List (List V)) : Prop :=
  FK b F ∧ IsPacking (completeEdges V \ F) P

/-- A decomposition of `K_V` in form `b`. -/
def Dec (b : Bool) (F : Finset (Sym2 V)) (P : List (List V)) : Prop :=
  FK b F ∧ IsDecomp (completeEdges V \ F) P

/-- An `(M, a, c)`-decomposition in form `b`, `M` the lengths of `P`. -/
def Gl (b : Bool) (P : List (List V)) (a c : ℕ) : Prop :=
  ∃ (F : Finset (Sym2 V)) (Q : List (List V)) (D₁ D₂ : List V), Dec b F (Q ++ [D₁, D₂]) ∧
    Q.map List.length = P.map List.length ∧ D₁.length = a ∧ D₂.length = c

theorem Gl.of {b : Bool} {P P' : List (List V)} {a c : ℕ}
    (hl : P'.map List.length = P.map List.length) (h : Gl b P' a c) : Gl b P a c := by
  obtain ⟨F, Q, D₁, D₂, h0, h1, h2, h3⟩ := h
  exact ⟨F, Q, D₁, D₂, h0, h1.trans hl, h2, h3⟩

theorem Gl.congr {b : Bool} {P : List (List V)} {a c a' c' : ℕ} (h : Gl b P a c) (ha : a = a')
    (hc : c = c') : Gl b P a' c' := by
  subst ha hc
  exact h

theorem leave_empty (P : List (List V)) :
    evenLeave (∅ : Finset (Sym2 V)) P = leave (completeEdges V) P := by
  rw [evenLeave, Finset.sdiff_empty]

theorem pk_false {F : Finset (Sym2 V)} {P : List (List V)} (h : Pk false F P) :
    F = ∅ ∧ IsPacking (completeEdges V) P := by
  obtain ⟨h1, h2⟩ := h
  have h1' : F = ∅ := h1
  subst h1'
  rw [Finset.sdiff_empty] at h2
  exact ⟨rfl, h2⟩

theorem pk_true {F : Finset (Sym2 V)} {P : List (List V)} (h : Pk true F P) :
    IsEvenPacking F P :=
  ⟨h.1, h.2⟩

theorem gl_of_goal {P : List (List V)} {a c : ℕ} (h : A31.Goal P a c) : Gl false P a c := by
  obtain ⟨Q, D₁, D₂, hD, h1, h2, h3⟩ := h
  exact ⟨∅, Q, D₁, D₂, ⟨rfl, by rwa [Finset.sdiff_empty]⟩, h1, h2, h3⟩

theorem gl_of_goalE {P : List (List V)} {a c : ℕ} (h : EvR.GoalE P a c) : Gl true P a c := by
  obtain ⟨F, Q, D₁, D₂, hF, hD, h1, h2, h3⟩ := h
  exact ⟨F, Q, D₁, D₂, ⟨hF, hD⟩, h1, h2, h3⟩

/-- **V Lemma 24**, either parity: the `(α, β)`-switch with origin `u ∈ Z` and terminus `t`. -/
theorem sw {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P) {α β u : V}
    (hαβ : α ≠ β) (hu : InZ (evenLeave F P) α β u) :
    ∃ (F' : Finset (Sym2 V)) (P' : List (List V)) (t : V), Pk b F' P' ∧
      P'.map List.length = P.map List.length ∧ InZ (evenLeave F P) α β t ∧ t ≠ u ∧
      evenLeave F' P' = symmDiff (evenLeave F P) {s(α, u), s(β, u), s(α, t), s(β, t)} ∧
      List.Forall₂ (SwitchedCycle α β) P P' ∧
      (F' = F ∨ F' = F.image (Sym2.map (Equiv.swap α β))) := by
  cases b with
  | false =>
    obtain ⟨rfl, hP'⟩ := pk_false hP
    rw [leave_empty] at hu
    obtain ⟨hZ, hS⟩ := exists_switch hαβ hP'
    obtain ⟨hv, hvu, -⟩ := hZ u hu
    obtain ⟨P', h1, h2, -, h4⟩ := hS u hu
    refine ⟨∅, P', _, ⟨rfl, by rwa [Finset.sdiff_empty]⟩, map_length_of_switched h2,
      by rw [leave_empty]; exact hv, hvu, by rw [leave_empty, leave_empty]; exact h4, h2,
      Or.inl rfl⟩
  | true =>
    obtain ⟨hZ, hS⟩ := exists_switch_even hαβ (pk_true hP)
    obtain ⟨hv, hvu, -⟩ := hZ u hu
    obtain ⟨F', P', h1, h2, h3, -, h5⟩ := hS u hu
    exact ⟨F', P', _, ⟨h1.oneFactor, h1.packing⟩, map_length_of_switched h3, hv, hvu, h5, h3, h2⟩

/-- A packing whose leave is one cycle `c` extends to a decomposition by adding `c`. -/
theorem decomp_of_leave_one {E : Finset (Sym2 V)} {P : List (List V)} (hP : IsPacking E P)
    {c : List V} (hc : IsCycleList c) (hL : leave E P = cyc c) : IsDecomp E (P ++ [c]) := by
  have hmem : ∀ e ∈ cycleEdges c, e ∈ E ∧ e ∉ edgesOf P := fun e he =>
    mem_leave.1 (by rw [hL]; exact mem_cyc.2 he)
  have hE : edgesOf (P ++ [c]) = edgesOf P ++ cycleEdges c := by simp [edgesOf]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hP.isCycle x hx
    · rw [List.mem_singleton] at hx
      rw [hx]
      exact hc
  · rw [hE, List.nodup_append]
    refine ⟨hP.nodup, nodup_cycleEdges hc, fun a ha b hb hab => ?_⟩
    subst hab
    exact (hmem a hb).2 ha
  · intro e he
    rw [hE, List.mem_append] at he
    rcases he with he | he
    · exact hP.subset e he
    · exact (hmem e he).1
  · intro e he
    rw [hE, List.mem_append]
    by_cases h : e ∈ edgesOf P
    · exact Or.inl h
    · right
      have h2 : e ∈ leave E P := mem_leave.2 ⟨he, h⟩
      rw [hL] at h2
      exact mem_cyc.1 h2

theorem fin1 {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P) {c : List V}
    (hc : IsCycleList c) (hL : evenLeave F P = cyc c) : Dec b F (P ++ [c]) :=
  ⟨hP.1, decomp_of_leave_one hP.2 hc hL⟩

theorem fin2 {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P) {c d : List V}
    (hc : IsCycleList c) (hd : IsCycleList d) (hcd : Disjoint (cyc c) (cyc d))
    (hL : evenLeave F P = cyc c ∪ cyc d) : Gl b P c.length d.length :=
  ⟨F, P, c, d, ⟨hP.1, CL.decomp_of_leave_pair hP.2 hc hd hcd hL⟩, rfl, rfl, rfl⟩

/-- **V Lemma 26** (Asym 2.14), either parity, for a leave with `k ≥ 2` components. -/
theorem a214 {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P) {k m₁ m₂ : ℕ}
    (h1 : 3 ≤ m₁) (h2 : 3 ≤ m₂) (hk1 : k + 1 ≤ m₁) (hk2 : k + 1 ≤ m₂) (hk : 2 ≤ k)
    (hcard : (evenLeave F P).card = m₁ + m₂) {w : V} (hw : deg (evenLeave F P) w = 4)
    (h02 : ∀ v, v ≠ w → deg (evenLeave F P) v = 0 ∨ deg (evenLeave F P) v = 2)
    (hc : NComp (evenLeave F P) k) : Gl b P m₁ m₂ := by
  cases b with
  | false =>
    obtain ⟨rfl, hP'⟩ := pk_false hP
    rw [leave_empty] at hcard hw h02 hc
    exact gl_of_goal (OD4.asym_2_14 hP' h1 h2 hk1 hk2 hcard hw h02 hc
      (fun h => absurd h (by omega)))
  | true =>
    exact gl_of_goalE (EvR.even_2_14 (pk_true hP) h1 h2 hk1 hk2 hcard hw h02 hc
      (fun h => absurd h (by omega)))

theorem card_eq {b : Bool} {F F' : Finset (Sym2 V)} {P P' : List (List V)} (hP : Pk b F P)
    (hP' : Pk b F' P') (hl : P'.map List.length = P.map List.length) :
    (evenLeave F' P').card = (evenLeave F P).card := by
  cases b with
  | false =>
    obtain ⟨rfl, h1⟩ := pk_false hP
    obtain ⟨rfl, h2⟩ := pk_false hP'
    rw [leave_empty, leave_empty]
    exact A31.card_leave_eq h1 h2 hl
  | true => exact EvR.evenLeave_card_eq' (pk_true hP) (pk_true hP') hl

/-- Asym 3.1 Case 1 (V Lemma 34 Case 1), either parity: three vertex-disjoint cycles. -/
theorem case1G {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} (hP : Pk b F P)
    {C D D' : List V} (hC : IsCycleList C) (hD : IsCycleList D) (hD' : IsCycleList D')
    (hL : evenLeave F P = cyc C ∪ cyc D ∪ cyc D')
    (hcard : (evenLeave F P).card = C.length + D.length + D'.length)
    (hCD : ∀ a ∈ C, a ∉ D) (hCD' : ∀ a ∈ C, a ∉ D') (hDD' : ∀ a ∈ D, a ∉ D') :
    Gl b P C.length (D.length + D'.length) := by
  cases b with
  | false =>
    obtain ⟨rfl, hP'⟩ := pk_false hP
    rw [leave_empty] at hL hcard
    exact gl_of_goal (A31.case1 hP' hC hD hD' hL hcard hCD hCD' hDD')
  | true => exact gl_of_goalE (EvR.case1E (pk_true hP) hC hD hD' hL hcard hCD hCD' hDD')

/-- A new leave inside `cycs Xs`, with `Xs` no longer than the old leave, is `cycs Xs`. -/
theorem new_leave {b : Bool} {F F' : Finset (Sym2 V)} {P P' : List (List V)} (hP : Pk b F P)
    (hP' : Pk b F' P') (hl : P'.map List.length = P.map List.length) {Xs : List (List V)}
    (hsub : evenLeave F' P' ⊆ cycs Xs)
    (hlen : (Xs.map List.length).sum ≤ (evenLeave F P).card) :
    evenLeave F' P' = cycs Xs ∧ (edgesOf Xs).Nodup := by
  have hc := card_eq hP hP' hl
  exact RG.eq_of_sub_card hsub (by rw [length_edgesOf, hc]; exact hlen)

/-- Splitting a decomposition `P ++ T` into the packing `P` with leave `cycs T`. -/
theorem split {b : Bool} {F : Finset (Sym2 V)} {P T : List (List V)} (hD : Dec b F (P ++ T)) :
    Pk b F P ∧ (∀ c ∈ T, IsCycleList c) ∧ (edgesOf T).Nodup ∧ evenLeave F P = cycs T := by
  obtain ⟨hF, hD⟩ := hD
  have hn := hD.nodup
  rw [edgesOf_append, List.nodup_append] at hn
  refine ⟨⟨hF, ⟨fun c hc => hD.isCycle c (List.mem_append_left _ hc), hn.1,
    fun e he => hD.subset e (by rw [edgesOf_append]; exact List.mem_append_left _ he)⟩⟩,
    fun c hc => hD.isCycle c (List.mem_append_right _ hc), hn.2.1, ?_⟩
  ext e
  rw [evenLeave, mem_leave, cycs, List.mem_toFinset]
  constructor
  · rintro ⟨he, hnP⟩
    have h := hD.cover e he
    rw [edgesOf_append, List.mem_append] at h
    exact h.resolve_left hnP
  · intro he
    exact ⟨hD.subset e (by rw [edgesOf_append]; exact List.mem_append_right _ he),
      fun hP => hn.2.2 e hP e he rfl⟩

theorem Dec.perm {b : Bool} {F : Finset (Sym2 V)} {X Y : List (List V)} (h : Dec b F X)
    (hp : X.Perm Y) : Dec b F Y :=
  ⟨h.1, h.2.perm hp⟩

/-- At most one edge of the 1-factor at a vertex. -/
theorem FK.unique {b : Bool} {F : Finset (Sym2 V)} (hF : FK b F) {v p q : V}
    (hp : s(v, p) ∈ F) (hq : s(v, q) ∈ F) : p = q := by
  cases b with
  | false =>
    have h0 : F = ∅ := hF
    rw [h0] at hp
    exact absurd hp (Finset.notMem_empty _)
  | true =>
    have hF' : IsOneFactor F := hF
    obtain ⟨e, -, hu⟩ := hF'.2 v
    have h1 := hu _ ⟨hp, Sym2.mem_mk_left _ _⟩
    have h2 := hu _ ⟨hq, Sym2.mem_mk_left _ _⟩
    rw [← h2] at h1
    exact Sym2.congr_right.1 h1

end Generic

/-! ## Cycle shapes -/

section Shapes

variable {V : Type*} [DecidableEq V]

theorem mem_cyc_tri {p q r : V} {e : Sym2 V} :
    e ∈ cyc [p, q, r] ↔ e = s(p, q) ∨ e = s(q, r) ∨ e = s(r, p) := by
  rw [mem_cyc, EvEnc.cycleEdges_three]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]

/-- The edges of a triangle are the pairs of distinct vertices of it. -/
theorem mem_cyc_tri' {T : List V} (hT : IsCycleList T) (hl : T.length = 3) {e : Sym2 V} :
    e ∈ cyc T ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ T := by
  obtain ⟨p, q, r, rfl⟩ : ∃ p q r, T = [p, q, r] := by
    match T, hl with
    | [p, q, r], _ => exact ⟨p, q, r, rfl⟩
  have hnd := hT.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hpq, hpr⟩, hqr⟩ := hnd
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_cyc_tri, Sym2.mk_isDiag_iff]
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h) <;> rw [Sym2.eq_iff] at h <;>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp_all; try (intro h; subst h; simp_all))
    · rintro ⟨hab, ha, hb⟩
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp_all [Sym2.eq_iff]

theorem cyc_tri_eq {T T' : List V} (hT : IsCycleList T) (hl : T.length = 3)
    (hT' : IsCycleList T') (hl' : T'.length = 3) (hm : ∀ v, v ∈ T ↔ v ∈ T') : cyc T = cyc T' := by
  ext e
  rw [mem_cyc_tri' hT hl, mem_cyc_tri' hT' hl']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun v hv => (hm v).1 (h2 v hv)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun v hv => (hm v).2 (h2 v hv)⟩

theorem tri_isCycle {x w a : V} (h1 : x ≠ w) (h2 : x ≠ a) (h3 : w ≠ a) :
    IsCycleList [x, w, a] :=
  ⟨by simp [h1, h2, h3], by simp⟩

/-- A triangle through distinct `x`, `w` is `[x, w, a]`. -/
theorem tri_norm {T : List V} (hT : IsCycleList T) (hl : T.length = 3) {x w : V} (hx : x ∈ T)
    (hw : w ∈ T) (hxw : x ≠ w) :
    ∃ a, x ≠ a ∧ w ≠ a ∧ (∀ v, v ∈ T ↔ v = x ∨ v = w ∨ v = a) ∧ cyc T = cyc [x, w, a] := by
  obtain ⟨p, q, r, rfl⟩ : ∃ p q r, T = [p, q, r] := by
    match T, hl with
    | [p, q, r], _ => exact ⟨p, q, r, rfl⟩
  have hnd := hT.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hpq, hpr⟩, hqr⟩ := hnd
  have key : ∃ a, x ≠ a ∧ w ≠ a ∧ ∀ v, (v = p ∨ v = q ∨ v = r) ↔ (v = x ∨ v = w ∨ v = a) := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hw
    rcases hx with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact absurd rfl hxw
    · exact ⟨r, hpr, hqr, fun v => by tauto⟩
    · exact ⟨q, hpq, Ne.symm hqr, fun v => by tauto⟩
    · exact ⟨r, hqr, hpr, fun v => by tauto⟩
    · exact absurd rfl hxw
    · exact ⟨p, Ne.symm hpq, Ne.symm hpr, fun v => by tauto⟩
    · exact ⟨q, Ne.symm hqr, hpq, fun v => by tauto⟩
    · exact ⟨p, Ne.symm hpr, Ne.symm hpq, fun v => by tauto⟩
    · exact absurd rfl hxw
  obtain ⟨a, hxa, hwa, hv⟩ := key
  have hm : ∀ v, v ∈ [p, q, r] ↔ v = x ∨ v = w ∨ v = a := by
    intro v
    rw [← hv v]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
  refine ⟨a, hxa, hwa, hm, cyc_tri_eq hT hl (tri_isCycle hxw hxa hwa) rfl fun v => ?_⟩
  rw [hm v]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]

/-- Two distinct vertices of a triangle span one of its edges. -/
theorem tri_edge {T : List V} (hT : IsCycleList T) (hl : T.length = 3) {p q : V} (hp : p ∈ T)
    (hq : q ∈ T) (hpq : p ≠ q) : s(p, q) ∈ cyc T := by
  rw [mem_cyc_tri' hT hl]
  refine ⟨by rw [Sym2.mk_isDiag_iff]; exact hpq, fun v hv => ?_⟩
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact hp
  · exact hq

/-- Reversing a cycle read from its first vertex keeps its edges. -/
theorem cyc_rev (a : V) (l : List V) : cyc (a :: l.reverse) = cyc (a :: l) := by
  ext e
  rw [mem_cyc, mem_cyc, cycleEdges_cons, cycleEdges_cons]
  have h : a :: (l.reverse ++ [a]) = (a :: (l ++ [a])).reverse := by simp
  rw [h, pe_reverse, List.mem_reverse]

theorem exists_snoc {l : List V} (h : l ≠ []) : ∃ m c, l = m ++ [c] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

/-- A cycle through the edge `v w`, written from `v` as `v :: w :: (m ++ [c'])`. -/
theorem cyc_adj {c : List V} (hc : IsCycleList c) {v w : V} (h : s(v, w) ∈ cyc c) :
    ∃ m c', IsCycleList (v :: w :: (m ++ [c'])) ∧ cyc (v :: w :: (m ++ [c'])) = cyc c ∧
      (v :: w :: (m ++ [c'])).Perm c := by
  have hv : v ∈ c := mem_of_mem_cycleEdges (mem_cyc.1 h) (Sym2.mem_mk_left _ _)
  obtain ⟨k, t, hk⟩ := exists_rotate_eq_cons hv
  have hc' : IsCycleList (v :: t) := by rw [← hk]; exact (isCycleList_rotate k).2 hc
  have hp : (v :: t).Perm c := by rw [← hk]; exact List.rotate_perm c k
  have hcyc : cyc (v :: t) = cyc c := by rw [← hk, cyc_rotate]
  have ht3 : 2 ≤ t.length := by have := hc'.2; simp at this; omega
  have ht : t ≠ [] := by rintro rfl; simp at ht3
  have h' : s(v, w) ∈ cycleEdges (v :: t) := by rw [← mem_cyc, hcyc]; exact h
  rcases RG.nbr_split hc'.1 ht h' with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr : r ≠ [] := by rintro rfl; simp at ht3
    obtain ⟨m, c', rfl⟩ := exists_snoc hr
    exact ⟨m, c', hc', hcyc, hp⟩
  · have hr : r ≠ [] := by rintro rfl; simp at ht3
    have hrev : (r ++ [w]).reverse = w :: r.reverse := by simp
    have hr' : r.reverse ≠ [] := by simpa using hr
    obtain ⟨m, c', hmc⟩ := exists_snoc hr'
    have hp2 : (v :: w :: (m ++ [c'])).Perm (v :: (r ++ [w])) := by
      rw [← hmc, ← hrev]
      exact (List.reverse_perm _).cons v
    refine ⟨m, c', ?_, ?_, hp2.trans hp⟩
    · exact ⟨hp2.nodup_iff.2 hc'.1, by rw [hp2.length_eq]; exact hc'.2⟩
    · rw [← hcyc, ← hmc, ← hrev, cyc_rev]

/-- A cycle through `y`, written as `z :: y :: (m ++ [z₁])` for a neighbour `z` of `y`. -/
theorem cyc_at {c : List V} (hc : IsCycleList c) {y : V} (hy : y ∈ c) :
    ∃ z m z₁, IsCycleList (z :: y :: (m ++ [z₁])) ∧ cyc (z :: y :: (m ++ [z₁])) = cyc c ∧
      (z :: y :: (m ++ [z₁])).Perm c := by
  obtain ⟨k, t, hk⟩ := exists_rotate_eq_cons hy
  have hc' : IsCycleList (y :: t) := by rw [← hk]; exact (isCycleList_rotate k).2 hc
  have ht3 : 2 ≤ t.length := by have := hc'.2; simp at this; omega
  have ht : t ≠ [] := by rintro rfl; simp at ht3
  obtain ⟨t', z, rfl⟩ := exists_snoc ht
  have hzy : s(z, y) ∈ cyc c := by
    rw [← cyc_rotate c k, hk, mem_cyc_snoc]
    exact Or.inr rfl
  obtain ⟨m, z₁, h1, h2, h3⟩ := cyc_adj hc hzy
  exact ⟨z, m, z₁, h1, h2, h3⟩

/-! ## V Lemma 24's last dot point -/

theorem mem_cycleEdges_swap_map {α β : V} {c : List V} {e : Sym2 V}
    (h : e ∈ cycleEdges (c.map (Equiv.swap α β))) :
    Sym2.map (Equiv.swap α β) e ∈ cycleEdges c := by
  rw [cycleEdges_map, List.mem_map] at h
  obtain ⟨a, ha, rfl⟩ := h
  rw [sym2_swap_swap]
  exact ha

theorem map_swap_fix {α β : V} {p : List V} (ha : α ∉ p) (hb : β ∉ p) :
    p.map (Equiv.swap α β) = p := by
  conv_rhs => rw [← List.map_id p]
  apply List.map_congr_left
  intro x hx
  exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))

/-- Every edge of a switched cycle is an edge of the old cycle or the `π`-image of one. -/
theorem switched_edge {α β : V} {c d : List V} (hc : c.Nodup) (h : SwitchedCycle α β c d)
    {e : Sym2 V} (he : e ∈ cycleEdges d) :
    e ∈ cycleEdges c ∨ Sym2.map (Equiv.swap α β) e ∈ cycleEdges c := by
  obtain ⟨h1, h2, h3⟩ := h
  have hswap : d = c.map (Equiv.swap α β) → e ∈ cycleEdges c ∨
      Sym2.map (Equiv.swap α β) e ∈ cycleEdges c := by
    rintro rfl
    exact Or.inr (mem_cycleEdges_swap_map he)
  by_cases ha : α ∈ c <;> by_cases hb : β ∈ c
  · rcases h3 ha hb with rfl | hd | ⟨k, p, q, hrot, hd⟩
    · exact Or.inl he
    · exact hswap hd
    · have hnd : (α :: (p ++ β :: q)).Nodup := by rw [← hrot]; exact List.nodup_rotate.2 hc
      have hαp : α ∉ p := fun h => (List.nodup_cons.1 hnd).1 (List.mem_append_left _ h)
      have hαq : α ∉ q := fun h => (List.nodup_cons.1 hnd).1
        (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have hnd2 := (List.nodup_cons.1 hnd).2
      have hβp : β ∉ p := fun h => (List.nodup_append.1 hnd2).2.2 β h β List.mem_cons_self rfl
      have hβq : β ∉ q := (List.nodup_cons.1 (List.nodup_append.1 hnd2).2.1).1
      have hold : ∀ x, x ∈ cycleEdges (α :: (p ++ β :: q)) → x ∈ cycleEdges c := fun x hx =>
        (cycleEdges_rotate c k).mem_iff.1 (by rw [hrot]; exact hx)
      have hold2 : cycleEdges (α :: (p ++ β :: q)) =
          pe (α :: (p ++ [β])) ++ pe (β :: (q ++ [α])) := cycleEdges_two α β p q
      have hswP : pe (β :: (p ++ [α])) =
          (pe (α :: (p ++ [β]))).map (Sym2.map (Equiv.swap α β)) := by
        rw [← pe_map]
        simp [map_swap_fix hαp hβp, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hswQ : pe (α :: (q ++ [β])) =
          (pe (β :: (q ++ [α]))).map (Sym2.map (Equiv.swap α β)) := by
        rw [← pe_map]
        simp [map_swap_fix hαq hβq, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rcases hd with rfl | rfl
      · rw [cycleEdges_two, List.mem_append] at he
        rcases he with he | he
        · right
          have h' : e ∈ pe (β :: (p ++ [α])) := by
            have hr : (α :: (p.reverse ++ [β])) = (β :: (p ++ [α])).reverse := by simp
            rw [hr, pe_reverse, List.mem_reverse] at he
            exact he
          rw [hswP, List.mem_map] at h'
          obtain ⟨a, ha', rfl⟩ := h'
          rw [sym2_swap_swap]
          exact hold a (by rw [hold2]; exact List.mem_append_left _ ha')
        · exact Or.inl (hold e (by rw [hold2]; exact List.mem_append_right _ he))
      · rw [cycleEdges_two, List.mem_append] at he
        rcases he with he | he
        · exact Or.inl (hold e (by rw [hold2]; exact List.mem_append_left _ he))
        · right
          have h' : e ∈ pe (α :: (q ++ [β])) := by
            have hr : (β :: (q.reverse ++ [α])) = (α :: (q ++ [β])).reverse := by simp
            rw [hr, pe_reverse, List.mem_reverse] at he
            exact he
          rw [hswQ, List.mem_map] at h'
          obtain ⟨a, ha', rfl⟩ := h'
          rw [sym2_swap_swap]
          exact hold a (by rw [hold2]; exact List.mem_append_right _ ha')
  · rcases h2 (Or.inl ⟨ha, hb⟩) with rfl | hd
    · exact Or.inl he
    · exact hswap hd
  · rcases h2 (Or.inr ⟨hb, ha⟩) with rfl | hd
    · exact Or.inl he
    · exact hswap hd
  · rw [h1 ha hb] at he
    exact Or.inl he

end Shapes

end O3K

end Alspach
