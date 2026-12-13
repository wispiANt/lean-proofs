module

public import Alspach.O4
public import Alspach.C5T
public import Alspach.LongL33

@[expose] public section

/-!
# V §4: no Hamilton cycle, many 3-, 4- or 5-cycles

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, Lemmas 16-19, 21, 22. Each builds the
decomposition of `K_n` from one of `K_{n-1}` (vertices `Option U`, `∞ = none`) or `K_{n-2}`
(vertices `U ⊕ Bool`, `∞₁ = inr false`, `∞₂ = inr true`) given by the inductive hypothesis
(`IndHyp`, file `IndHyp.lean`).

* Lemma 16 (`nOddNoHamMany3s`): `D` an `(M)`-decomposition of `K_{n-1}` with 1-factor `I`; add the
  triangles `(∞, a, b)`, `ab ∈ I` (`tri`).
* Lemma 17 (`nEvenNoHamMany3s`): `D` an `(M, n-2)`-decomposition of `K_{n-1}`, `C` its
  `(n-2)`-cycle, `x ∉ C`; `C = I ∪ I₁` (`pairUp C`, `pairUp (C.rotate 1)`); new 1-factor
  `I + ∞x`, triangles on `I₁`.
* Lemma 18 (`nOddNoHamMany4s`): `D` an `(M, 5)`-decomposition of `K_{n-2}`, `C = (x,y,a,z,b)`;
  `D₂ = (∞₁,x,y,∞₂), (∞₁,y,a,z), (∞₂,x,b,z)`, `D₁` = 4-cycles `(∞₁,u,∞₂,v)` on `U - {x,y,z}`.
* Lemma 19 (`nEvenNoHamMany4s`): `D` an `(M)`-decomposition of `K_{n-2}` with 1-factor `I`;
  new 1-factor `I + ∞₁∞₂`, `D₁` = 4-cycles `(∞₁,u,∞₂,v)` on `U`.
* Lemma 21 (`nOddNoHamMany5s`): `D` an `(M, n-1)`-decomposition of `K_{n-1}` with 1-factor `I`,
  `C` its Hamilton cycle; Lemma 20 (C5T, `fiveCycleTrick`) on `C ∪ I` and `∞`.
* Lemma 22 (`nEvenNoHamMany5s`): `D` an `(M, (n-2)^3)`-decomposition of `K_{n-2}` with 1-factor
  `I`; `C₃ = I₁ ∪ I₂`; Lemma 20 on `C₁ ∪ I₁` with `∞₁` and on `C₂ ∪ I₂` with `∞₂`; 1-factor
  `I + ∞₁∞₂`.

Proof method (as in `O4.lean`): every edge off the new 1-factor lies on a new cycle, and the
cycle lengths sum to the number of those edges; `O4.isDecomp_of_cover` gives the decomposition.

V assumes `n ≥ 15` (odd) / `n ≥ 16` (even) via Lemma 2; the constructions need only the small
bounds stated on each lemma.
-/

namespace Alspach.Z345

open Finset

variable {U : Type*} [DecidableEq U]

/-! ## Counting -/

theorem choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  have h : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ' m 1
  rw [h, Nat.choose_one_right, add_comm]

theorem card_completeEdges_option (U : Type*) [Fintype U] [DecidableEq U] :
    (completeEdges (Option U)).card = (completeEdges U).card + Fintype.card U := by
  rw [card_completeEdges, card_completeEdges, Fintype.card_option, choose_two_succ]

theorem card_completeEdges_sum (U : Type*) [Fintype U] [DecidableEq U] :
    (completeEdges (U ⊕ Bool)).card = (completeEdges U).card + 2 * Fintype.card U + 1 := by
  rw [card_completeEdges, card_completeEdges, Fintype.card_sum, Fintype.card_bool,
    show Fintype.card U + 2 = Fintype.card U + 1 + 1 from rfl, choose_two_succ, choose_two_succ]
  omega

theorem card_sdiff_add {V : Type*} [DecidableEq V] {E F : Finset (Sym2 V)} (h : F ⊆ E) :
    (E \ F).card + F.card = E.card := by
  rw [Finset.card_sdiff_of_subset h]; have := Finset.card_le_card h; omega

/-! ## Lists of vertices -/

theorem exists_list_compl [Fintype U] (s : Finset U) :
    ∃ t : List U, t.Nodup ∧ (∀ u, u ∈ t ↔ u ∉ s) ∧ t.length + s.card = Fintype.card U := by
  refine ⟨sᶜ.toList, Finset.nodup_toList _, fun u => by simp, ?_⟩
  rw [Finset.length_toList, Finset.card_compl]
  have := Finset.card_le_univ s
  omega

theorem mem_of_nodup_card [Fintype U] {l : List U} (hnd : l.Nodup)
    (hl : l.length = Fintype.card U) (u : U) : u ∈ l := by
  have h : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hl])
  exact List.mem_toFinset.1 (h ▸ Finset.mem_univ u)

theorem mem_edgesOf_map {W : Type*} [DecidableEq W] (f : U → W) {cs : List (List U)}
    {e : Sym2 U} (he : e ∈ edgesOf cs) : Sym2.map f e ∈ edgesOf (cs.map (List.map f)) := by
  rw [edgesOf_map]; exact List.mem_map.2 ⟨e, he, rfl⟩

/-- Two cycles of a packing share no edge. -/
theorem disj_of_nodup {c : List U} {cs : List (List U)} (h : (edgesOf (c :: cs)).Nodup)
    {e : Sym2 U} (he : e ∈ cycleEdges c) (he' : e ∈ edgesOf cs) : False := by
  rw [edgesOf_cons, List.nodup_append] at h
  exact h.2.2 _ he _ he' rfl

theorem nodup_tail {c : List U} {cs : List (List U)} (h : (edgesOf (c :: cs)).Nodup) :
    (edgesOf cs).Nodup := by
  rw [edgesOf_cons, List.nodup_append] at h
  exact h.2.1

/-! ## Triangles `(∞, a, b)` on edges `ab` -/

theorem out_eq (e : Sym2 U) : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e

/-- The triangle `(∞, a, b)` on the edge `e = ab` (`∞ = none`). -/
noncomputable def tri (e : Sym2 U) : List (Option U) :=
  [none, some (Quot.out e).1, some (Quot.out e).2]

theorem tri_edges (e : Sym2 U) : cycleEdges (tri e) =
    [s(none, some (Quot.out e).1), s(some (Quot.out e).1, some (Quot.out e).2),
      s(some (Quot.out e).2, none)] := by
  rw [tri, cycleEdges_cons]; rfl

theorem tri_isCycle {e : Sym2 U} (he : ¬ e.IsDiag) : IsCycleList (tri e) := by
  have hne : (Quot.out e).1 ≠ (Quot.out e).2 := by
    intro h; apply he; rw [← out_eq e, h]; exact Sym2.mk_isDiag_iff.2 rfl
  exact isCycleList_iff.2 ⟨by simp [tri, hne], by simp [tri]⟩

theorem tri_mem_apex {e : Sym2 U} {v : U} (hv : v ∈ e) :
    s(none, some v) ∈ cycleEdges (tri e) := by
  rw [tri_edges]
  have h : v ∈ s((Quot.out e).1, (Quot.out e).2) := by rw [out_eq]; exact hv
  rcases Sym2.mem_iff.1 h with h | h
  · rw [h]; simp
  · rw [h]; simp

theorem tri_mem_inner (e : Sym2 U) : Sym2.map some e ∈ cycleEdges (tri e) := by
  rw [tri_edges]
  have h : Sym2.map some e = s(some (Quot.out e).1, some (Quot.out e).2) := by
    calc Sym2.map some e = Sym2.map some s((Quot.out e).1, (Quot.out e).2) := by rw [out_eq]
      _ = s(some (Quot.out e).1, some (Quot.out e).2) := rfl
  rw [h]; simp

theorem tris_isCycle {es : List (Sym2 U)} (h : ∀ e ∈ es, ¬ e.IsDiag) :
    ∀ c ∈ es.map tri, IsCycleList c := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  exact tri_isCycle (h e he)

theorem tris_lengths (es : List (Sym2 U)) :
    (es.map tri).map List.length = List.replicate es.length 3 := by
  rw [List.map_map]
  exact List.eq_replicate_iff.2 ⟨by simp, fun b hb => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb; rfl⟩

/-! ## An even cycle is two matchings -/

/-- The edges `l[0]l[1], l[2]l[3], ...`. -/
def pairUp : List U → List (Sym2 U)
  | [] => []
  | [_] => []
  | a :: b :: r => s(a, b) :: pairUp r

theorem pairUp_cc (a b : U) (r : List U) : pairUp (a :: b :: r) = s(a, b) :: pairUp r := rfl

theorem pairUp_verts : ∀ (l : List U), ∀ e ∈ pairUp l, ∀ v ∈ e, v ∈ l
  | [], e, he, _, _ => by simp [pairUp] at he
  | [_], e, he, _, _ => by simp [pairUp] at he
  | a :: b :: r, e, he, v, hv => by
    rw [pairUp_cc] at he
    rcases List.mem_cons.1 he with rfl | he
    · rcases Sym2.mem_iff.1 hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (pairUp_verts r e he v hv))

theorem pairUp_cover : ∀ (l : List U), l.length % 2 = 0 → ∀ v ∈ l, ∃ e ∈ pairUp l, v ∈ e
  | [], _, v, hv => by simp at hv
  | [_], h, _, _ => by simp at h
  | a :: b :: r, h, v, hv => by
    rw [pairUp_cc]
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨s(v, b), List.mem_cons_self .., Sym2.mem_mk_left _ _⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨s(a, v), List.mem_cons_self .., Sym2.mem_mk_right _ _⟩
    obtain ⟨e, he, hve⟩ := pairUp_cover r (by simp only [List.length_cons] at h; omega) v hv
    exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

theorem pairUp_unique : ∀ (l : List U), l.Nodup → ∀ e ∈ pairUp l, ∀ e' ∈ pairUp l,
    ∀ v, v ∈ e → v ∈ e' → e = e'
  | [], _, e, he, _, _, _, _, _ => by simp [pairUp] at he
  | [_], _, e, he, _, _, _, _, _ => by simp [pairUp] at he
  | a :: b :: r, hnd, e, he, e', he', v, hv, hv' => by
    rw [pairUp_cc] at he he'
    have hr : r.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
    have ha : a ∉ r := fun h => (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ h)
    have hb : b ∉ r := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
    have hab : ∀ w, w ∈ s(a, b) → w ∉ r := by
      intro w hw
      rcases Sym2.mem_iff.1 hw with h | h <;> rw [h] <;> assumption
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · rfl
    · exact absurd (pairUp_verts r _ he' v hv') (hab v hv)
    · exact absurd (pairUp_verts r _ he v hv) (hab v hv')
    · exact pairUp_unique r hr e he e' he' v hv hv'

theorem pairUp_nondiag : ∀ (l : List U), l.Nodup → ∀ e ∈ pairUp l, ¬ e.IsDiag
  | [], _, e, he => by simp [pairUp] at he
  | [_], _, e, he => by simp [pairUp] at he
  | a :: b :: r, hnd, e, he => by
    rw [pairUp_cc] at he
    rcases List.mem_cons.1 he with rfl | he
    · rw [Sym2.mk_isDiag_iff]
      intro h
      rw [h] at hnd
      simp at hnd
    · exact pairUp_nondiag r (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2 e he

theorem pairUp_length : ∀ (l : List U), l.length % 2 = 0 → (pairUp l).length = l.length / 2
  | [], _ => by simp [pairUp]
  | [_], h => by simp at h
  | a :: b :: r, h => by
    rw [pairUp_cc, List.length_cons,
      pairUp_length r (by simp only [List.length_cons] at h; omega)]
    simp only [List.length_cons]
    omega

theorem pe_sub_append : ∀ (l m : List U), ∀ e ∈ pe l, e ∈ pe (l ++ m)
  | [], _, e, he => by simp at he
  | [_], _, e, he => by simp at he
  | a :: b :: t, m, e, he => by
    rw [pe_cons_cons, List.mem_cons] at he
    rw [List.cons_append, List.cons_append, pe_cons_cons, List.mem_cons]
    rcases he with he | he
    · exact Or.inl he
    · refine Or.inr ?_
      have := pe_sub_append (b :: t) m e he
      rwa [List.cons_append] at this

theorem pairUp_sub_pe : ∀ (l : List U), ∀ e ∈ pairUp l, e ∈ pe l
  | [], e, he => by simp [pairUp] at he
  | [_], e, he => by simp [pairUp] at he
  | a :: b :: r, e, he => by
    rw [pairUp_cc] at he
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have h := pairUp_sub_pe r e he
      rw [pe_cons_cons]
      refine List.mem_cons_of_mem _ ?_
      cases r with
      | nil => simp at h
      | cons c r => rw [pe_cons_cons]; exact List.mem_cons_of_mem _ h

/-- Each edge of the path `l ++ [z]` (`l` of even length) is in `pairUp l` or in
`pairUp (l.tail ++ [z])`. -/
theorem pe_split : ∀ (l : List U) (z : U), l.length % 2 = 0 → ∀ e ∈ pe (l ++ [z]),
    e ∈ pairUp l ∨ e ∈ pairUp (l.tail ++ [z])
  | [], _, _, e, he => by simp at he
  | [_], _, h, _, _ => by simp at h
  | [a, b], z, _, e, he => by
    simp only [List.cons_append, List.nil_append, pe_cons_cons, pe_single, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · left; rw [pairUp_cc]; exact List.mem_cons_self ..
    · right
      show s(b, z) ∈ pairUp [b, z]
      rw [pairUp_cc]; exact List.mem_cons_self ..
  | a :: b :: c :: r, z, h, e, he => by
    have hr : (c :: r).length % 2 = 0 := by simp only [List.length_cons] at h ⊢; omega
    simp only [List.cons_append, pe_cons_cons, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · left; rw [pairUp_cc]; exact List.mem_cons_self ..
    · right
      show s(b, c) ∈ pairUp (b :: c :: (r ++ [z]))
      rw [pairUp_cc]; exact List.mem_cons_self ..
    · have h2 := pe_split (c :: r) z hr e (by rw [List.cons_append]; exact he)
      rcases h2 with h2 | h2
      · left; rw [pairUp_cc]; exact List.mem_cons_of_mem _ h2
      · right
        show e ∈ pairUp (b :: c :: (r ++ [z]))
        rw [pairUp_cc]; exact List.mem_cons_of_mem _ h2

theorem cycleEdges_split {C : List U} (hC : C.length % 2 = 0) {e : Sym2 U}
    (he : e ∈ cycleEdges C) : e ∈ pairUp C ∨ e ∈ pairUp (C.rotate 1) := by
  cases C with
  | nil => simp [cycleEdges] at he
  | cons a t =>
    rw [cycleEdges_cons] at he
    rw [rotate_one_cons]
    exact pe_split (a :: t) a hC e (by rw [List.cons_append]; exact he)

theorem pairUp_sub_cycle {C : List U} {e : Sym2 U} (he : e ∈ pairUp C) : e ∈ cycleEdges C := by
  cases C with
  | nil => simp [pairUp] at he
  | cons a t =>
    rw [cycleEdges_cons]
    have := pe_sub_append (a :: t) [a] e (pairUp_sub_pe _ e he)
    rwa [List.cons_append] at this

theorem pairUp_rot_sub_cycle {C : List U} {e : Sym2 U} (he : e ∈ pairUp (C.rotate 1)) :
    e ∈ cycleEdges C :=
  (cycleEdges_rotate_one C).mem_iff.1 (pairUp_sub_cycle he)

/-- A Hamilton cycle of even length is two 1-factors; this is one of them. -/
theorem pairUp_oneFactor [Fintype U] {C : List U} (hnd : C.Nodup) (hall : ∀ u, u ∈ C)
    (he : C.length % 2 = 0) : IsOneFactor (pairUp C).toFinset := by
  refine ⟨fun e h => pairUp_nondiag C hnd e (List.mem_toFinset.1 h), fun v => ?_⟩
  obtain ⟨e, he1, hv⟩ := pairUp_cover C he v (hall v)
  exact ⟨e, ⟨List.mem_toFinset.2 he1, hv⟩, fun e' h =>
    pairUp_unique C hnd e' (List.mem_toFinset.1 h.1) e he1 v h.2 hv⟩

/-! ## Lemma 20 (C5T) as edge facts -/

/-- V Lemma 20 applied to `C ∪ F` (`C` a Hamilton cycle, `F` a 1-factor sharing no edge with it)
and `∞ = none`: `|U|/2` 5-cycles covering every edge `∞u` and every edge of `C ∪ F`. -/
theorem c5_star [Fintype U] {C : List U} (hC : IsCycleList C) (hall : ∀ u, u ∈ C)
    {F : Finset (Sym2 U)} (hF : IsOneFactor F) (hdisj : ∀ e ∈ cycleEdges C, e ∉ F) :
    ∃ cs : List (List (Option U)), (∀ c ∈ cs, IsCycleList c) ∧
      (∀ u : U, s(none, some u) ∈ edgesOf cs) ∧
      (∀ e ∈ cycleEdges C, Sym2.map some e ∈ edgesOf cs) ∧
      (∀ e ∈ F, Sym2.map some e ∈ edgesOf cs) ∧
      cs.map List.length = List.replicate (Fintype.card U / 2) 5 := by
  obtain ⟨G, hadj⟩ : ∃ G : SimpleGraph U, ∀ v w,
      G.Adj v w ↔ (s(v, w) ∈ cycleEdges C ∨ s(v, w) ∈ F) ∧ v ≠ w :=
    ⟨SimpleGraph.fromEdgeSet {e | e ∈ cycleEdges C ∨ e ∈ F},
      fun v w => SimpleGraph.fromEdgeSet_adj _⟩
  let _ : DecidableRel G.Adj := Classical.decRel _
  have hdeg : ∀ v, G.degree v = 3 := by
    intro v
    obtain ⟨y, z, hyz, hn⟩ := L33.nbrs hC (hall v)
    have hmF := hF.mate_mem v
    have hmy : mate F v ≠ y := fun h => hdisj _ ((hn y).2 (Or.inl rfl)) (h ▸ hmF)
    have hmz : mate F v ≠ z := fun h => hdisj _ ((hn z).2 (Or.inr rfl)) (h ▸ hmF)
    have hset : G.neighborFinset v = {y, z, mate F v} := by
      ext t
      rw [SimpleGraph.mem_neighborFinset, hadj]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h | h, -⟩
        · rcases (hn t).1 h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hF.eq_mate h))
      · intro h
        have hm : s(v, t) ∈ cycleEdges C ∨ s(v, t) ∈ F := by
          rcases h with h | h | h
          · exact Or.inl ((hn t).2 (Or.inl h))
          · exact Or.inl ((hn t).2 (Or.inr h))
          · rw [h]; exact Or.inr hmF
        refine ⟨hm, fun hvt => ?_⟩
        rcases hm with hm | hm
        · exact not_isDiag_of_mem_cycleEdges hC hm (Sym2.mk_isDiag_iff.2 hvt)
        · exact hF.1 _ hm (Sym2.mk_isDiag_iff.2 hvt)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
    exact Finset.card_eq_three.2 ⟨y, z, mate F v, hyz, Ne.symm hmy, Ne.symm hmz, rfl⟩
  let I : G.Subgraph :=
    { verts := Set.univ
      Adj := fun p q => s(p, q) ∈ F
      adj_sub := fun {p q} h =>
        (hadj p q).2 ⟨Or.inr h, fun hpq => hF.1 _ h (Sym2.mk_isDiag_iff.2 hpq)⟩
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun p q h => by
        show s(q, p) ∈ F
        rw [Sym2.eq_swap]; exact h⟩ }
  have hI : I.IsPerfectMatching := by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    exact ⟨mate F v, hF.mate_mem v, fun w hw => hF.eq_mate hw⟩
  obtain ⟨cs, hcd, hlen, h5⟩ := fiveCycleTrick G hdeg hI
  have hmem : ∀ e ∈ (apexJoin G).edgeSet, e ∈ edgesOf cs := fun e he => by
    have h : (edgesOf cs).count e = 1 := hcd.2 e he
    exact List.count_pos_iff.1 (by omega)
  refine ⟨cs, fun c hc => (hcd.1 c hc).1, fun u => hmem _ ((SimpleGraph.mem_edgeSet _).2 trivial),
    fun e he => ?_, fun e he => ?_, ?_⟩
  · induction e using Sym2.ind with
    | h p q =>
      refine hmem _ ?_
      show s(some p, some q) ∈ (apexJoin G).edgeSet
      exact (SimpleGraph.mem_edgeSet _).2 ((hadj p q).2 ⟨Or.inl he,
        fun h => not_isDiag_of_mem_cycleEdges hC he (Sym2.mk_isDiag_iff.2 h)⟩)
  · induction e using Sym2.ind with
    | h p q =>
      refine hmem _ ?_
      show s(some p, some q) ∈ (apexJoin G).edgeSet
      exact (SimpleGraph.mem_edgeSet _).2 ((hadj p q).2 ⟨Or.inr he,
        fun h => hF.1 _ he (Sym2.mk_isDiag_iff.2 h)⟩)
  · exact List.eq_replicate_iff.2 ⟨by rw [List.length_map, hlen], fun b hb => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact h5 c hc⟩

/-! ## Ancestor lists -/

theorem entries_lt {n : ℕ} {L M : List ℕ} (hA : IsAncestor n L) (hML : ∀ m ∈ M, m ∈ L)
    (hM : nu n M = 0) : ∀ m ∈ M, 3 ≤ m ∧ m + 1 ≤ n := by
  intro m hm
  obtain ⟨h1, h2⟩ := hA.1.1 m (hML m hm)
  have hne : m ≠ n := fun h => (List.count_eq_zero.1 hM) (by rw [← h]; exact hm)
  exact ⟨h1, by omega⟩

/-- V: "it follows from (5) in the definition of ancestor lists that any cycle length in `M` is at
most `n - 3`" (when the list has a 4- or a 5-cycle). -/
theorem entries_le_of {n : ℕ} {L M : List ℕ} (hA : IsAncestor n L) (hML : ∀ m ∈ M, m ∈ L)
    (hM : nu n M = 0) (h45 : 4 ∈ L ∨ 5 ∈ L) : ∀ m ∈ M, 3 ≤ m ∧ m + 3 ≤ n := by
  intro m hm
  obtain ⟨hb1, hb2⟩ := hA.1.1 m (hML m hm)
  refine ⟨hb1, ?_⟩
  have hne : m ≠ n := fun h => (List.count_eq_zero.1 hM) (by rw [← h]; exact hm)
  by_contra hc
  have hpos : 0 < nu m L := List.count_pos_iff.2 (hML m hm)
  have h1 : 1 ≤ nu (n - 2) L + nu (n - 1) L := by
    rcases (show m = n - 2 ∨ m = n - 1 by omega) with h | h <;> (rw [h] at hpos; omega)
  obtain ⟨h4, h5⟩ := hA.2.2.2.2.2.1 h1
  rcases h45 with h | h
  · have : 0 < nu 4 L := List.count_pos_iff.2 h
    omega
  · have : 0 < nu 5 L := List.count_pos_iff.2 h
    omega

/-! ## V Lemma 16: `n` odd, many 3-cycles -/

section Steps

variable [Fintype U]

/-- Lemma 16, the construction: `{F} ∪ D` decomposing `K_U` (`|U|` even) to a decomposition of
`K_{Option U}` with lengths `(M, 3^{|F|})`: add the triangles `(∞, a, b)`, `ab ∈ F`. -/
theorem odd3_step {M : List ℕ} {F : Finset (Sym2 U)} (hF : IsOneFactor F) {D : List (List U)}
    (hD : IsDecomp (completeEdges U \ F) D) (hM : D.map List.length = M) :
    ∃ cs : List (List (Option U)), IsDecomp (completeEdges (Option U)) cs ∧
      cs.map List.length = M ++ List.replicate F.card 3 := by
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (Option U)),
      cs = D.map (List.map some) ++ F.toList.map tri := ⟨_, rfl⟩
  have hDm : ∀ e ∈ edgesOf D, Sym2.map some e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append]; exact List.mem_append_left _ (mem_edgesOf_map _ he)
  have htri : ∀ e0 ∈ F, ∀ e ∈ cycleEdges (tri e0), e ∈ edgesOf cs := fun e0 he0 e he => by
    rw [hcs, edgesOf_append]
    exact List.mem_append_right _
      (mem_edgesOf.2 ⟨tri e0, List.mem_map.2 ⟨e0, Finset.mem_toList.2 he0, rfl⟩, he⟩)
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c0, hc0, rfl⟩ | hc
    · exact (hD.isCycle c0 hc0).map (Option.some_injective _)
    · exact tris_isCycle (fun e he => hF.1 e (Finset.mem_toList.1 he)) c hc
  have hapex : ∀ v : U, s((none : Option U), some v) ∈ edgesOf cs := by
    intro v
    obtain ⟨e0, ⟨he0, hv⟩, -⟩ := hF.2 v
    exact htri e0 he0 _ (tri_mem_apex hv)
  have hcov : ∀ e ∈ completeEdges (Option U), e ∈ edgesOf cs := by
    intro e he
    rw [mem_completeEdges] at he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with _ | u <;> rcases q with _ | v
      · exact absurd (Sym2.mk_isDiag_iff.2 rfl) he
      · exact hapex v
      · rw [Sym2.eq_swap]; exact hapex u
      · have huv : u ≠ v := by rintro rfl; exact he (Sym2.mk_isDiag_iff.2 rfl)
        by_cases hF0 : s(u, v) ∈ F
        · exact htri _ hF0 _ (tri_mem_inner _)
        · exact hDm _ (hD.cover _ (Finset.mem_sdiff.2
            ⟨mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)), hF0⟩))
  have hlens : cs.map List.length = M ++ List.replicate F.card 3 := by
    rw [hcs, List.map_append, map_length_map, hM, tris_lengths, Finset.length_toList]
  have hsubU : F ⊆ completeEdges U := fun e he => mem_completeEdges.2 (hF.1 e he)
  have hcU := card_sdiff_add hsubU
  have hF2 := O4.card_oneFactor_mul_two hF
  have hK := card_completeEdges_option U
  have hDsum := hD.sum_length
  rw [hM] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (Option U)).card := by
    rw [hlens, List.sum_append, List.sum_replicate, smul_eq_mul]
    omega
  exact ⟨cs, O4.isDecomp_of_cover hcyc hcov hsum, hlens⟩

/-! ## V Lemma 17: `n` even, many 3-cycles -/

/-- Lemma 17, the construction: `C :: D0` decomposing `K_U` (`|U|` odd, `C` of length `|U| - 1`)
to `{F'} ∪ cs` decomposing `K_{Option U}`: `F' = pairUp C + ∞x` (`x ∉ C`), triangles on
`pairUp (C.rotate 1)`. -/
theorem even3_step {M : List ℕ} {C : List U} {D0 : List (List U)}
    (hD : IsDecomp (completeEdges U) (C :: D0)) (hC : C.length + 1 = Fintype.card U)
    (hCe : C.length % 2 = 0) (hM : D0.map List.length = M) :
    ∃ (F' : Finset (Sym2 (Option U))) (cs : List (List (Option U))), IsOneFactor F' ∧
      IsDecomp (completeEdges (Option U) \ F') cs ∧
      cs.map List.length = M ++ List.replicate (C.length / 2) 3 := by
  have hCc : IsCycleList C := hD.isCycle _ (List.mem_cons_self ..)
  have hnd := (isCycleList_iff.1 hCc).1
  obtain ⟨x, hxC, hallC⟩ := O4.exists_miss hnd hC
  have hJe : (C.rotate 1).length % 2 = 0 := by rw [List.length_rotate]; exact hCe
  have hJnd : (C.rotate 1).Nodup := List.nodup_rotate.2 hnd
  obtain ⟨F', hF'⟩ : ∃ F' : Finset (Sym2 (Option U)),
      F' = insert s(none, some x) ((pairUp C).toFinset.image (Sym2.map some)) := ⟨_, rfl⟩
  have hnone : ∀ e0 : Sym2 U, (none : Option U) ∉ Sym2.map some e0 := fun e0 h => by
    obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 h
    exact Option.some_ne_none a ha
  have hF'1 : IsOneFactor F' := by
    rw [hF']
    refine ⟨fun e he => ?_, fun w => ?_⟩
    · rcases Finset.mem_insert.1 he with rfl | he
      · simp
      · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
        rw [Sym2.isDiag_map (Option.some_injective _)]
        exact pairUp_nondiag C hnd e0 (List.mem_toFinset.1 he0)
    · rcases w with _ | u
      · refine ⟨s(none, some x), ⟨Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩, ?_⟩
        rintro e ⟨he, hwe⟩
        rcases Finset.mem_insert.1 he with rfl | he
        · rfl
        · obtain ⟨e0, -, rfl⟩ := Finset.mem_image.1 he
          exact absurd hwe (hnone e0)
      · by_cases hux : u = x
        · rw [hux]
          refine ⟨s(none, some x), ⟨Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩, ?_⟩
          rintro e ⟨he, hwe⟩
          rcases Finset.mem_insert.1 he with rfl | he
          · rfl
          · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
            obtain ⟨a, ha, hax⟩ := Sym2.mem_map.1 hwe
            have hax' : a = x := Option.some_injective _ hax
            exact absurd (hax' ▸ pairUp_verts C e0 (List.mem_toFinset.1 he0) a ha) hxC
        · obtain ⟨e0, he0, hue0⟩ := pairUp_cover C hCe u (hallC u hux)
          refine ⟨Sym2.map some e0, ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (List.mem_toFinset.2 he0)), Sym2.mem_map.2 ⟨u, hue0, rfl⟩⟩, ?_⟩
          rintro e ⟨he, hwe⟩
          rcases Finset.mem_insert.1 he with rfl | he
          · exfalso
            rcases Sym2.mem_iff.1 hwe with h | h
            · exact Option.some_ne_none _ h
            · exact hux (Option.some_injective _ h)
          · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 he
            obtain ⟨a, ha, hau⟩ := Sym2.mem_map.1 hwe
            have hau' : a = u := Option.some_injective _ hau
            rw [hau'] at ha
            rw [pairUp_unique C hnd e1 (List.mem_toFinset.1 he1) e0 he0 u ha hue0]
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (Option U)),
      cs = D0.map (List.map some) ++ (pairUp (C.rotate 1)).map tri := ⟨_, rfl⟩
  have hD0m : ∀ e ∈ edgesOf D0, Sym2.map some e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append]; exact List.mem_append_left _ (mem_edgesOf_map _ he)
  have htri : ∀ e0 ∈ pairUp (C.rotate 1), ∀ e ∈ cycleEdges (tri e0), e ∈ edgesOf cs :=
    fun e0 he0 e he => by
      rw [hcs, edgesOf_append]
      exact List.mem_append_right _ (mem_edgesOf.2 ⟨tri e0, List.mem_map.2 ⟨e0, he0, rfl⟩, he⟩)
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c0, hc0, rfl⟩ | hc
    · exact (hD.isCycle c0 (List.mem_cons_of_mem _ hc0)).map (Option.some_injective _)
    · exact tris_isCycle (pairUp_nondiag _ hJnd) c hc
  have hcov : ∀ e ∈ completeEdges (Option U) \ F', e ∈ edgesOf cs := by
    intro e he
    rw [Finset.mem_sdiff, mem_completeEdges] at he
    obtain ⟨hdiag, hnF⟩ := he
    have hapex : ∀ v : U, s((none : Option U), some v) ∉ F' →
        s((none : Option U), some v) ∈ edgesOf cs := by
      intro v hv
      have hvx : v ≠ x := by
        rintro rfl; exact hv (by rw [hF']; exact Finset.mem_insert_self _ _)
      obtain ⟨e0, he0, hve0⟩ :=
        pairUp_cover (C.rotate 1) hJe v (List.mem_rotate.2 (hallC v hvx))
      exact htri e0 he0 _ (tri_mem_apex hve0)
    induction e using Sym2.ind with
    | h p q =>
      rcases p with _ | u <;> rcases q with _ | v
      · exact absurd (Sym2.mk_isDiag_iff.2 rfl) hdiag
      · exact hapex v hnF
      · rw [Sym2.eq_swap] at hnF ⊢; exact hapex u hnF
      · have huv : u ≠ v := by rintro rfl; exact hdiag (Sym2.mk_isDiag_iff.2 rfl)
        have h1 := hD.cover s(u, v) (mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)))
        rw [edgesOf_cons, List.mem_append] at h1
        rcases h1 with h1 | h1
        · rcases cycleEdges_split hCe h1 with h2 | h2
          · exact (hnF (by
              rw [hF']
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
                (List.mem_toFinset.2 h2)))).elim
          · exact htri _ h2 _ (tri_mem_inner _)
        · exact hD0m _ h1
  have hJl := pairUp_length (C.rotate 1) hJe
  rw [List.length_rotate] at hJl
  have hlens : cs.map List.length = M ++ List.replicate (C.length / 2) 3 := by
    rw [hcs, List.map_append, map_length_map, hM, tris_lengths, hJl]
  have hsubW : F' ⊆ completeEdges (Option U) := fun e he => mem_completeEdges.2 (hF'1.1 e he)
  have hcW := card_sdiff_add hsubW
  have hF'2 := O4.card_oneFactor_mul_two hF'1
  rw [Fintype.card_option] at hF'2
  have hK := card_completeEdges_option U
  have hDsum := hD.sum_length
  rw [List.map_cons, List.sum_cons, hM] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (Option U) \ F').card := by
    rw [hlens, List.sum_append, List.sum_replicate, smul_eq_mul]
    omega
  exact ⟨F', cs, hF'1, O4.isDecomp_of_cover hcyc hcov hsum, hlens⟩

/-! ## V Lemma 18: `n` odd, many 4-cycles -/

/-- Lemma 18, the construction: `[x,y,a,z,b] :: D0` decomposing `K_U` (`|U|` odd) to a
decomposition of `K_{U ⊕ Bool}`: `D0`, the 4-cycles `(∞₁,u,∞₂,v)` on `U - {x,y,z}`, and
`(∞₁,x,y,∞₂)`, `(∞₁,y,a,z)`, `(∞₂,x,b,z)`. -/
theorem odd4_step {M : List ℕ} {x y a z b : U} {D0 : List (List U)}
    (hD : IsDecomp (completeEdges U) ([x, y, a, z, b] :: D0)) (hM : D0.map List.length = M)
    (hU : Fintype.card U % 2 = 1) :
    ∃ cs : List (List (U ⊕ Bool)), IsDecomp (completeEdges (U ⊕ Bool)) cs ∧
      cs.map List.length = M ++ List.replicate ((Fintype.card U - 3) / 2 + 3) 4 := by
  have hCc : IsCycleList [x, y, a, z, b] := hD.isCycle _ (List.mem_cons_self ..)
  have hnd := (isCycleList_iff.1 hCc).1
  have hxy : x ≠ y := by rintro rfl; simp at hnd
  have hxa : x ≠ a := by rintro rfl; simp at hnd
  have hxz : x ≠ z := by rintro rfl; simp at hnd
  have hxb : x ≠ b := by rintro rfl; simp at hnd
  have hya : y ≠ a := by rintro rfl; simp at hnd
  have hyz : y ≠ z := by rintro rfl; simp at hnd
  have hyb : y ≠ b := by rintro rfl; simp at hnd
  have haz : a ≠ z := by rintro rfl; simp at hnd
  have hab : a ≠ b := by rintro rfl; simp at hnd
  have hzb : z ≠ b := by rintro rfl; simp at hnd
  obtain ⟨t, htnd, htmem, htlen⟩ := exists_list_compl ({x, y, z} : Finset U)
  rw [Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at htlen
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (U ⊕ Bool)), cs = D0.map (List.map Sum.inl) ++
      (O4.quads t ++ [[Sum.inr false, Sum.inl x, Sum.inl y, Sum.inr true],
        [Sum.inr false, Sum.inl y, Sum.inl a, Sum.inl z],
        [Sum.inr true, Sum.inl x, Sum.inl b, Sum.inl z]]) := ⟨_, rfl⟩
  have hD0m : ∀ e ∈ edgesOf D0, Sym2.map Sum.inl e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append]; exact List.mem_append_left _ (mem_edgesOf_map _ he)
  have hqm : ∀ e ∈ edgesOf (O4.quads t), e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append, edgesOf_append]
    exact List.mem_append_right _ (List.mem_append_left _ he)
  have hE : ∀ e ∈ [s(Sum.inr false, Sum.inl x), s(Sum.inl x, Sum.inl y),
      s(Sum.inl y, Sum.inr true), s(Sum.inr true, Sum.inr false),
      s(Sum.inr false, Sum.inl y), s(Sum.inl y, Sum.inl a), s(Sum.inl a, Sum.inl z),
      s(Sum.inl z, Sum.inr false),
      s(Sum.inr true, Sum.inl x), s(Sum.inl x, Sum.inl b), s(Sum.inl b, Sum.inl z),
      s(Sum.inl z, Sum.inr true)], e ∈ edgesOf cs := by
    intro e he
    rw [hcs, edgesOf_append, edgesOf_append]
    refine List.mem_append_right _ (List.mem_append_right _ ?_)
    rw [edgesOf_cons, edgesOf_cons, edgesOf_cons, O4.cycleEdges_four, O4.cycleEdges_four,
      O4.cycleEdges_four]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs] at hc
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨c0, hc0, rfl⟩ | hc | rfl | rfl | rfl
    · exact (hD.isCycle c0 (List.mem_cons_of_mem _ hc0)).map Sum.inl_injective
    · exact O4.quads_isCycle t htnd c hc
    · exact isCycleList_iff.2 ⟨by simp [hxy], by simp⟩
    · exact isCycleList_iff.2 ⟨by simp [hya, hyz, haz], by simp⟩
    · exact isCycleList_iff.2 ⟨by simp [hxb, hxz, Ne.symm hzb], by simp⟩
  have hmix : ∀ (u : U) (c : Bool), s(Sum.inl u, Sum.inr c) ∈ edgesOf cs := by
    intro u c
    by_cases hux : u = x
    · subst hux; cases c <;> exact hE _ (by simp)
    by_cases huy : u = y
    · subst huy; cases c <;> exact hE _ (by simp)
    by_cases huz : u = z
    · subst huz; cases c <;> exact hE _ (by simp)
    have hut : u ∈ t := (htmem u).2 (by simp [hux, huy, huz])
    obtain ⟨h1, h2⟩ := O4.quads_mem t (by omega) u hut
    cases c
    · rw [Sym2.eq_swap]; exact hqm _ h1
    · rw [Sym2.eq_swap]; exact hqm _ h2
  have hCe : cycleEdges [x, y, a, z, b] = [s(x, y), s(y, a), s(a, z), s(z, b), s(b, x)] := by
    rw [cycleEdges_cons]; rfl
  have hcov : ∀ e ∈ completeEdges (U ⊕ Bool), e ∈ edgesOf cs := by
    intro e he
    rw [mem_completeEdges] at he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with u | c <;> rcases q with v | d
      · have huv : u ≠ v := by rintro rfl; exact he (Sym2.mk_isDiag_iff.2 rfl)
        have h1 := hD.cover s(u, v) (mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)))
        rw [edgesOf_cons, List.mem_append] at h1
        rcases h1 with h1 | h1
        · rw [hCe] at h1
          rw [show s(Sum.inl u, Sum.inl v) = Sym2.map Sum.inl s(u, v) from rfl]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> exact hE _ (by simp)
        · exact hD0m _ h1
      · exact hmix u d
      · rw [Sym2.eq_swap]; exact hmix v c
      · cases c <;> cases d
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) he
        · exact hE _ (by simp)
        · exact hE _ (by simp)
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) he
  have hq := O4.quads_lengths t (by omega)
  rw [show t.length = Fintype.card U - 3 by omega] at hq
  have hlens : cs.map List.length = M ++ List.replicate ((Fintype.card U - 3) / 2 + 3) 4 := by
    rw [hcs, List.map_append, map_length_map, hM, List.map_append, hq, List.replicate_add]
    rfl
  have hK := card_completeEdges_sum U
  have hDsum := hD.sum_length
  rw [List.map_cons, List.sum_cons, hM] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (U ⊕ Bool)).card := by
    rw [hlens, List.sum_append, List.sum_replicate, smul_eq_mul]
    have h5 : [x, y, a, z, b].length = 5 := rfl
    omega
  exact ⟨cs, O4.isDecomp_of_cover hcyc hcov hsum, hlens⟩

/-! ## V Lemma 19: `n` even, many 4-cycles -/

/-- Lemma 19, the construction: `{F} ∪ D` decomposing `K_U` to `{F + ∞₁∞₂} ∪ D ∪ D₁` decomposing
`K_{U ⊕ Bool}`, `D₁` the 4-cycles `(∞₁,u,∞₂,v)` on `U`. -/
theorem even4_step {M : List ℕ} {F : Finset (Sym2 U)} (hF : IsOneFactor F)
    {D : List (List U)} (hD : IsDecomp (completeEdges U \ F) D) (hM : D.map List.length = M) :
    ∃ (F' : Finset (Sym2 (U ⊕ Bool))) (cs : List (List (U ⊕ Bool))), IsOneFactor F' ∧
      IsDecomp (completeEdges (U ⊕ Bool) \ F') cs ∧
      cs.map List.length = M ++ List.replicate (Fintype.card U / 2) 4 := by
  obtain ⟨t, htnd, htmem, htlen⟩ := exists_list_compl (∅ : Finset U)
  rw [Finset.card_empty, add_zero] at htlen
  have hF2 := O4.card_oneFactor_mul_two hF
  obtain ⟨F', hF'⟩ : ∃ F' : Finset (Sym2 (U ⊕ Bool)),
      F' = insert s(Sum.inr false, Sum.inr true) (F.image (Sym2.map Sum.inl)) := ⟨_, rfl⟩
  have hF'1 : IsOneFactor F' := by rw [hF']; exact O4.isOneFactor_extend hF
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (U ⊕ Bool)),
      cs = D.map (List.map Sum.inl) ++ O4.quads t := ⟨_, rfl⟩
  have hDm : ∀ e ∈ edgesOf D, Sym2.map Sum.inl e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append]; exact List.mem_append_left _ (mem_edgesOf_map _ he)
  have hqm : ∀ e ∈ edgesOf (O4.quads t), e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append]; exact List.mem_append_right _ he
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c0, hc0, rfl⟩ | hc
    · exact (hD.isCycle c0 hc0).map Sum.inl_injective
    · exact O4.quads_isCycle t htnd c hc
  have hmix : ∀ (u : U) (c : Bool), s(Sum.inl u, Sum.inr c) ∈ edgesOf cs := by
    intro u c
    obtain ⟨h1, h2⟩ := O4.quads_mem t (by omega) u ((htmem u).2 (by simp))
    cases c
    · rw [Sym2.eq_swap]; exact hqm _ h1
    · rw [Sym2.eq_swap]; exact hqm _ h2
  have hcov : ∀ e ∈ completeEdges (U ⊕ Bool) \ F', e ∈ edgesOf cs := by
    intro e he
    rw [Finset.mem_sdiff, mem_completeEdges] at he
    obtain ⟨hdiag, hnF⟩ := he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with u | c <;> rcases q with v | d
      · have huv : u ≠ v := by rintro rfl; exact hdiag (Sym2.mk_isDiag_iff.2 rfl)
        have hnF0 : s(u, v) ∉ F := fun h => hnF (by
          rw [hF']; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
        exact hDm _ (hD.cover _ (Finset.mem_sdiff.2
          ⟨mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)), hnF0⟩))
      · exact hmix u d
      · rw [Sym2.eq_swap]; exact hmix v c
      · cases c <;> cases d
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) hdiag
        · exact (hnF (by rw [hF']; exact Finset.mem_insert_self _ _)).elim
        · exact (hnF (by rw [hF', Sym2.eq_swap]; exact Finset.mem_insert_self _ _)).elim
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) hdiag
  have hq := O4.quads_lengths t (by omega)
  have hlens : cs.map List.length = M ++ List.replicate (Fintype.card U / 2) 4 := by
    rw [hcs, List.map_append, map_length_map, hM, hq, htlen]
  have hsubU : F ⊆ completeEdges U := fun e he => mem_completeEdges.2 (hF.1 e he)
  have hsubW : F' ⊆ completeEdges (U ⊕ Bool) := fun e he => mem_completeEdges.2 (hF'1.1 e he)
  have hcU := card_sdiff_add hsubU
  have hcW := card_sdiff_add hsubW
  have hF'2 := O4.card_oneFactor_mul_two hF'1
  rw [Fintype.card_sum, Fintype.card_bool] at hF'2
  have hK := card_completeEdges_sum U
  have hDsum := hD.sum_length
  rw [hM] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (U ⊕ Bool) \ F').card := by
    rw [hlens, List.sum_append, List.sum_replicate, smul_eq_mul]
    omega
  exact ⟨F', cs, hF'1, O4.isDecomp_of_cover hcyc hcov hsum, hlens⟩

/-! ## V Lemma 21: `n` odd, many 5-cycles -/

/-- Lemma 21, the construction: `{F} ∪ (C :: D0)` decomposing `K_U` (`C` Hamilton) to a
decomposition of `K_{Option U}`: `D0` and Lemma 20 on `C ∪ F`. -/
theorem odd5_step {M : List ℕ} {F : Finset (Sym2 U)} (hF : IsOneFactor F) {C : List U}
    {D0 : List (List U)} (hD : IsDecomp (completeEdges U \ F) (C :: D0))
    (hC : C.length = Fintype.card U) (hM : D0.map List.length = M) :
    ∃ cs : List (List (Option U)), IsDecomp (completeEdges (Option U)) cs ∧
      cs.map List.length = M ++ List.replicate (Fintype.card U / 2) 5 := by
  have hCc : IsCycleList C := hD.isCycle _ (List.mem_cons_self ..)
  have hall := mem_of_nodup_card (isCycleList_iff.1 hCc).1 hC
  have hdisj : ∀ e ∈ cycleEdges C, e ∉ F := fun e he =>
    (Finset.mem_sdiff.1 (hD.subset e (mem_edgesOf.2 ⟨C, List.mem_cons_self .., he⟩))).2
  obtain ⟨c5, h5cyc, h5apex, h5C, h5F, h5len⟩ := c5_star hCc hall hF hdisj
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (Option U)),
      cs = D0.map (List.map some) ++ c5 := ⟨_, rfl⟩
  have hD0m : ∀ e ∈ edgesOf D0, Sym2.map some e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append]; exact List.mem_append_left _ (mem_edgesOf_map _ he)
  have h5m : ∀ e ∈ edgesOf c5, e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append]; exact List.mem_append_right _ he
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨c0, hc0, rfl⟩ | hc
    · exact (hD.isCycle c0 (List.mem_cons_of_mem _ hc0)).map (Option.some_injective _)
    · exact h5cyc c hc
  have hcov : ∀ e ∈ completeEdges (Option U), e ∈ edgesOf cs := by
    intro e he
    rw [mem_completeEdges] at he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with _ | u <;> rcases q with _ | v
      · exact absurd (Sym2.mk_isDiag_iff.2 rfl) he
      · exact h5m _ (h5apex v)
      · rw [Sym2.eq_swap]; exact h5m _ (h5apex u)
      · have huv : u ≠ v := by rintro rfl; exact he (Sym2.mk_isDiag_iff.2 rfl)
        by_cases hF0 : s(u, v) ∈ F
        · exact h5m _ (h5F _ hF0)
        · have h1 := hD.cover s(u, v) (Finset.mem_sdiff.2
            ⟨mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)), hF0⟩)
          rw [edgesOf_cons, List.mem_append] at h1
          rcases h1 with h1 | h1
          · exact h5m _ (h5C _ h1)
          · exact hD0m _ h1
  have hlens : cs.map List.length = M ++ List.replicate (Fintype.card U / 2) 5 := by
    rw [hcs, List.map_append, map_length_map, hM, h5len]
  have hsubU : F ⊆ completeEdges U := fun e he => mem_completeEdges.2 (hF.1 e he)
  have hcU := card_sdiff_add hsubU
  have hF2 := O4.card_oneFactor_mul_two hF
  have hK := card_completeEdges_option U
  have hDsum := hD.sum_length
  rw [List.map_cons, List.sum_cons, hM] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (Option U)).card := by
    rw [hlens, List.sum_append, List.sum_replicate, smul_eq_mul]
    omega
  exact ⟨cs, O4.isDecomp_of_cover hcyc hcov hsum, hlens⟩

/-! ## V Lemma 22: `n` even, many 5-cycles -/

/-- `∞_b` is `none`, `u` is `some u`. -/
def apexMap (b : Bool) : Option U → U ⊕ Bool
  | none => Sum.inr b
  | some u => Sum.inl u

theorem apexMap_inj (b : Bool) : Function.Injective (apexMap (U := U) b) := by
  intro p q h
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some v => exact absurd h (by simp [apexMap])
  | some u =>
    cases q with
    | none => exact absurd h (by simp [apexMap])
    | some v =>
      simp only [apexMap, Sum.inl.injEq] at h
      rw [h]

/-- Lemma 22, the construction: `{F} ∪ (C₁ :: C₂ :: C₃ :: D0)` decomposing `K_U` (Hamilton
cycles `Cᵢ`) to `{F + ∞₁∞₂} ∪ cs` decomposing `K_{U ⊕ Bool}`: `C₃ = I₁ ∪ I₂`, Lemma 20 on
`C₁ ∪ I₁` with `∞₁` and on `C₂ ∪ I₂` with `∞₂`. -/
theorem even5_step {M : List ℕ} {F : Finset (Sym2 U)} (hF : IsOneFactor F)
    {C1 C2 C3 : List U} {D0 : List (List U)}
    (hD : IsDecomp (completeEdges U \ F) (C1 :: C2 :: C3 :: D0))
    (h1 : C1.length = Fintype.card U) (h2 : C2.length = Fintype.card U)
    (h3 : C3.length = Fintype.card U) (hM : D0.map List.length = M) :
    ∃ (F' : Finset (Sym2 (U ⊕ Bool))) (cs : List (List (U ⊕ Bool))), IsOneFactor F' ∧
      IsDecomp (completeEdges (U ⊕ Bool) \ F') cs ∧
      cs.map List.length = M ++ List.replicate (Fintype.card U) 5 := by
  have hF2 := O4.card_oneFactor_mul_two hF
  have hmem : ∀ c, c = C1 ∨ c = C2 ∨ c = C3 → c ∈ C1 :: C2 :: C3 :: D0 := by
    rintro c (rfl | rfl | rfl) <;> simp
  have hC1 : IsCycleList C1 := hD.isCycle _ (hmem _ (Or.inl rfl))
  have hC2 : IsCycleList C2 := hD.isCycle _ (hmem _ (Or.inr (Or.inl rfl)))
  have hC3 : IsCycleList C3 := hD.isCycle _ (hmem _ (Or.inr (Or.inr rfl)))
  have hall1 := mem_of_nodup_card (isCycleList_iff.1 hC1).1 h1
  have hall2 := mem_of_nodup_card (isCycleList_iff.1 hC2).1 h2
  have hnd3 := (isCycleList_iff.1 hC3).1
  have hall3 := mem_of_nodup_card hnd3 h3
  have he3 : C3.length % 2 = 0 := by omega
  have hnd := hD.nodup
  have hnd' := nodup_tail hnd
  have hdisj13 : ∀ e ∈ cycleEdges C1, e ∈ cycleEdges C3 → False := fun e h h' =>
    disj_of_nodup hnd h (mem_edgesOf.2 ⟨C3, by simp, h'⟩)
  have hdisj23 : ∀ e ∈ cycleEdges C2, e ∈ cycleEdges C3 → False := fun e h h' =>
    disj_of_nodup hnd' h (mem_edgesOf.2 ⟨C3, by simp, h'⟩)
  have hoff : ∀ c, c = C1 ∨ c = C2 ∨ c = C3 → ∀ e ∈ cycleEdges c, e ∉ F := by
    intro c hc e he
    exact (Finset.mem_sdiff.1 (hD.subset e (mem_edgesOf.2 ⟨c, hmem c hc, he⟩))).2
  have hI1 : IsOneFactor (pairUp C3).toFinset := pairUp_oneFactor hnd3 hall3 he3
  have hI2 : IsOneFactor (pairUp (C3.rotate 1)).toFinset :=
    pairUp_oneFactor (List.nodup_rotate.2 hnd3) (fun u => List.mem_rotate.2 (hall3 u))
      (by rw [List.length_rotate]; exact he3)
  obtain ⟨c1, h1cyc, h1apex, h1C, h1F, h1len⟩ := c5_star hC1 hall1 hI1
    (fun e he hI => hdisj13 e he (pairUp_sub_cycle (List.mem_toFinset.1 hI)))
  obtain ⟨c2, h2cyc, h2apex, h2C, h2F, h2len⟩ := c5_star hC2 hall2 hI2
    (fun e he hI => hdisj23 e he (pairUp_rot_sub_cycle (List.mem_toFinset.1 hI)))
  obtain ⟨F', hF'⟩ : ∃ F' : Finset (Sym2 (U ⊕ Bool)),
      F' = insert s(Sum.inr false, Sum.inr true) (F.image (Sym2.map Sum.inl)) := ⟨_, rfl⟩
  have hF'1 : IsOneFactor F' := by rw [hF']; exact O4.isOneFactor_extend hF
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (U ⊕ Bool)), cs = D0.map (List.map Sum.inl) ++
      c1.map (List.map (apexMap false)) ++ c2.map (List.map (apexMap true)) := ⟨_, rfl⟩
  have hD0m : ∀ e ∈ edgesOf D0, Sym2.map Sum.inl e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append, edgesOf_append]
    exact List.mem_append_left _ (List.mem_append_left _ (mem_edgesOf_map _ he))
  have hc1m : ∀ e ∈ edgesOf c1, Sym2.map (apexMap false) e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append, edgesOf_append]
    exact List.mem_append_left _ (List.mem_append_right _ (mem_edgesOf_map _ he))
  have hc2m : ∀ e ∈ edgesOf c2, Sym2.map (apexMap true) e ∈ edgesOf cs := fun e he => by
    rw [hcs, edgesOf_append]
    exact List.mem_append_right _ (mem_edgesOf_map _ he)
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs, List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map] at hc
    rcases hc with (⟨c0, hc0, rfl⟩ | ⟨c0, hc0, rfl⟩) | ⟨c0, hc0, rfl⟩
    · exact (hD.isCycle c0 (by simp [hc0])).map Sum.inl_injective
    · exact (h1cyc c0 hc0).map (apexMap_inj false)
    · exact (h2cyc c0 hc0).map (apexMap_inj true)
  have hcov : ∀ e ∈ completeEdges (U ⊕ Bool) \ F', e ∈ edgesOf cs := by
    intro e he
    rw [Finset.mem_sdiff, mem_completeEdges] at he
    obtain ⟨hdiag, hnF⟩ := he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with u | c <;> rcases q with v | d
      · have huv : u ≠ v := by rintro rfl; exact hdiag (Sym2.mk_isDiag_iff.2 rfl)
        have hnF0 : s(u, v) ∉ F := fun h => hnF (by
          rw [hF']; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
        have hc := hD.cover _ (Finset.mem_sdiff.2
          ⟨mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)), hnF0⟩)
        rw [edgesOf_cons, edgesOf_cons, edgesOf_cons, List.mem_append, List.mem_append,
          List.mem_append] at hc
        rcases hc with hc | hc | hc | hc
        · exact hc1m _ (h1C _ hc)
        · exact hc2m _ (h2C _ hc)
        · rcases cycleEdges_split he3 hc with hp | hp
          · exact hc1m _ (h1F _ (List.mem_toFinset.2 hp))
          · exact hc2m _ (h2F _ (List.mem_toFinset.2 hp))
        · exact hD0m _ hc
      · cases d
        · rw [Sym2.eq_swap]; exact hc1m _ (h1apex u)
        · rw [Sym2.eq_swap]; exact hc2m _ (h2apex u)
      · cases c
        · exact hc1m _ (h1apex v)
        · exact hc2m _ (h2apex v)
      · cases c <;> cases d
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) hdiag
        · exact (hnF (by rw [hF']; exact Finset.mem_insert_self _ _)).elim
        · exact (hnF (by rw [hF', Sym2.eq_swap]; exact Finset.mem_insert_self _ _)).elim
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) hdiag
  have hlens : cs.map List.length = M ++ List.replicate (Fintype.card U) 5 := by
    rw [hcs, List.map_append, List.map_append, map_length_map, map_length_map, map_length_map,
      hM, h1len, h2len, List.append_assoc, ← List.replicate_add,
      show Fintype.card U / 2 + Fintype.card U / 2 = Fintype.card U by omega]
  have hsubU : F ⊆ completeEdges U := fun e he => mem_completeEdges.2 (hF.1 e he)
  have hsubW : F' ⊆ completeEdges (U ⊕ Bool) := fun e he => mem_completeEdges.2 (hF'1.1 e he)
  have hcU := card_sdiff_add hsubU
  have hcW := card_sdiff_add hsubW
  have hF'2 := O4.card_oneFactor_mul_two hF'1
  rw [Fintype.card_sum, Fintype.card_bool] at hF'2
  have hK := card_completeEdges_sum U
  have hDsum := hD.sum_length
  rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
    hM] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (U ⊕ Bool) \ F').card := by
    rw [hlens, List.sum_append, List.sum_replicate, smul_eq_mul]
    omega
  exact ⟨F', cs, hF'1, O4.isDecomp_of_cover hcyc hcov hsum, hlens⟩

end Steps

/-! ## The lemmas as V states them -/

/-- **V Lemma 16** (`nOddNoHamMany3s`). If `n` is odd, Theorem 1 holds below `n`, and
`(M, 3^{(n-1)/2})` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 3^{(n-1)/2})`-decomposition. (V assumes `n ≥ 15`; `n ≥ 3` suffices here.) -/
theorem nOddNoHamMany3s {n : ℕ} (hIH : IndHyp n) (hn : Odd n) (h3 : 3 ≤ n) {M : List ℕ}
    (hA : IsAncestor n (M ++ List.replicate ((n - 1) / 2) 3)) (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n - 1) / 2) 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 3 := ⟨(n - 3) / 2, by have := Nat.odd_iff.1 hn; omega⟩
  rw [show (2 * j + 3 - 1) / 2 = j + 1 by omega] at hA ⊢
  have hle := entries_lt hA (fun m hm => List.mem_append_left _ hm) hM
  have hsum := hA.1.2
  rw [show (2 * j + 3 - 1) / 2 = j + 1 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hsum
  have hadm : IsAdmissible (2 * j + 2) M := by
    refine ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hle m hm; exact ⟨h1, by omega⟩
    · rw [show (2 * j + 2 - 1) / 2 = j by omega]; nlinarith
  obtain ⟨F, cs, hF, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * j + 2)) (by omega) (Fintype.card_fin _) hadm).even
      (by rw [Fintype.card_fin]; exact ⟨j + 1, by ring⟩)
  obtain ⟨cs', hD', hlen'⟩ := odd3_step hF hD hlen
  have hFc : F.card = j + 1 := by
    have := O4.card_oneFactor_mul_two hF
    rw [Fintype.card_fin] at this
    omega
  rw [hFc] at hlen'
  have hW : Fintype.card (Option (Fin (2 * j + 2))) = 2 * j + 3 := by
    rw [Fintype.card_option, Fintype.card_fin]
  exact (MDecomp.of_odd (by rw [hW]; exact ⟨j + 1, by ring⟩) hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)

/-- **V Lemma 17** (`nEvenNoHamMany3s`). If `n` is even, Theorem 1 holds below `n`, and
`(M, 3^{(n-2)/2})` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 3^{(n-2)/2})`-decomposition. (V assumes `n ≥ 16`; `n ≥ 6` suffices here.) -/
theorem nEvenNoHamMany3s {n : ℕ} (hIH : IndHyp n) (hn : Even n) (h6 : 6 ≤ n) {M : List ℕ}
    (hA : IsAncestor n (M ++ List.replicate ((n - 2) / 2) 3)) (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n - 2) / 2) 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 6 := ⟨(n - 6) / 2, by have := Nat.even_iff.1 hn; omega⟩
  rw [show (2 * j + 6 - 2) / 2 = j + 2 by omega] at hA ⊢
  have hle := entries_lt hA (fun m hm => List.mem_append_left _ hm) hM
  have hsum := hA.1.2
  rw [show (2 * j + 6 - 1) / 2 = j + 2 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hsum
  have hadm : IsAdmissible (2 * j + 5) ((2 * j + 4) :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hle m hm; exact ⟨h1, by omega⟩
    · rw [List.sum_cons, show (2 * j + 5 - 1) / 2 = j + 2 by omega]; nlinarith
  obtain ⟨cs, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * j + 5)) (by omega) (Fintype.card_fin _) hadm).odd
      (by rw [Fintype.card_fin]; exact ⟨j + 2, by ring⟩)
  rcases cs with _ | ⟨C, D0⟩
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨hClen, hD0⟩ := hlen
  obtain ⟨F', cs', hF', hD', hlen'⟩ :=
    even3_step hD (by rw [hClen, Fintype.card_fin]) (by omega) hD0
  rw [hClen, show (2 * j + 4) / 2 = j + 2 by omega] at hlen'
  have hW : Fintype.card (Option (Fin (2 * j + 5))) = 2 * j + 6 := by
    rw [Fintype.card_option, Fintype.card_fin]
  exact (MDecomp.of_even (by rw [hW]; exact ⟨j + 3, by ring⟩) hF' hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)

/-- **V Lemma 18** (`nOddNoHamMany4s`). If `n` is odd, Theorem 1 holds below `n`, and
`(M, 4^{(n+1)/2})` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 4^{(n+1)/2})`-decomposition. (V assumes `n ≥ 15`; `n ≥ 7` suffices here.) -/
theorem nOddNoHamMany4s {n : ℕ} (hIH : IndHyp n) (hn : Odd n) (h7 : 7 ≤ n) {M : List ℕ}
    (hA : IsAncestor n (M ++ List.replicate ((n + 1) / 2) 4)) (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n + 1) / 2) 4) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 7 := ⟨(n - 7) / 2, by have := Nat.odd_iff.1 hn; omega⟩
  rw [show (2 * j + 7 + 1) / 2 = j + 4 by omega] at hA ⊢
  have hle := entries_le_of hA (fun m hm => List.mem_append_left _ hm) hM
    (Or.inl (List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩)))
  have hsum := hA.1.2
  rw [show (2 * j + 7 - 1) / 2 = j + 3 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hsum
  have hadm : IsAdmissible (2 * j + 5) (5 :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hle m hm; exact ⟨h1, by omega⟩
    · rw [List.sum_cons, show (2 * j + 5 - 1) / 2 = j + 2 by omega]; nlinarith
  obtain ⟨cs, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * j + 5)) (by omega) (Fintype.card_fin _) hadm).odd
      (by rw [Fintype.card_fin]; exact ⟨j + 2, by ring⟩)
  rcases cs with _ | ⟨H, D0⟩
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨hHlen, hD0⟩ := hlen
  obtain ⟨x, y, a, z, b, rfl⟩ : ∃ x y a z b, H = [x, y, a, z, b] := by
    rcases H with _ | ⟨x, _ | ⟨y, _ | ⟨a, _ | ⟨z, _ | ⟨b, _ | ⟨w, r⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at hHlen <;> try omega
    exact ⟨x, y, a, z, b, rfl⟩
  obtain ⟨cs', hD', hlen'⟩ := odd4_step hD hD0 (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin, show (2 * j + 5 - 3) / 2 + 3 = j + 4 by omega] at hlen'
  have hW : Fintype.card (Fin (2 * j + 5) ⊕ Bool) = 2 * j + 7 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  exact (MDecomp.of_odd (by rw [hW]; exact ⟨j + 3, by ring⟩) hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)

/-- **V Lemma 19** (`nEvenNoHamMany4s`). If `n` is even, Theorem 1 holds below `n`, and
`(M, 4^{(n-2)/2})` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 4^{(n-2)/2})`-decomposition. (V assumes `n ≥ 16`; `n ≥ 4` suffices here.) -/
theorem nEvenNoHamMany4s {n : ℕ} (hIH : IndHyp n) (hn : Even n) (h4 : 4 ≤ n) {M : List ℕ}
    (hA : IsAncestor n (M ++ List.replicate ((n - 2) / 2) 4)) (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n - 2) / 2) 4) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 4 := ⟨(n - 4) / 2, by have := Nat.even_iff.1 hn; omega⟩
  rw [show (2 * j + 4 - 2) / 2 = j + 1 by omega] at hA ⊢
  have hle := entries_le_of hA (fun m hm => List.mem_append_left _ hm) hM
    (Or.inl (List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩)))
  have hsum := hA.1.2
  rw [show (2 * j + 4 - 1) / 2 = j + 1 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hsum
  have hadm : IsAdmissible (2 * j + 2) M := by
    refine ⟨fun m hm => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hle m hm; exact ⟨h1, by omega⟩
    · rw [show (2 * j + 2 - 1) / 2 = j by omega]; nlinarith
  obtain ⟨F, cs, hF, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * j + 2)) (by omega) (Fintype.card_fin _) hadm).even
      (by rw [Fintype.card_fin]; exact ⟨j + 1, by ring⟩)
  obtain ⟨F', cs', hF', hD', hlen'⟩ := even4_step hF hD hlen
  rw [Fintype.card_fin, show (2 * j + 2) / 2 = j + 1 by omega] at hlen'
  have hW : Fintype.card (Fin (2 * j + 2) ⊕ Bool) = 2 * j + 4 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  exact (MDecomp.of_even (by rw [hW]; exact ⟨j + 2, by ring⟩) hF' hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)

/-- **V Lemma 21** (`nOddNoHamMany5s`). If `n` is odd, Theorem 1 holds below `n`, and
`(M, 5^{(n-1)/2})` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 5^{(n-1)/2})`-decomposition. (V assumes `n ≥ 15`; `n ≥ 5` suffices here.) -/
theorem nOddNoHamMany5s {n : ℕ} (hIH : IndHyp n) (hn : Odd n) (h5 : 5 ≤ n) {M : List ℕ}
    (hA : IsAncestor n (M ++ List.replicate ((n - 1) / 2) 5)) (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n - 1) / 2) 5) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 5 := ⟨(n - 5) / 2, by have := Nat.odd_iff.1 hn; omega⟩
  rw [show (2 * j + 5 - 1) / 2 = j + 2 by omega] at hA ⊢
  have hle := entries_lt hA (fun m hm => List.mem_append_left _ hm) hM
  have hsum := hA.1.2
  rw [show (2 * j + 5 - 1) / 2 = j + 2 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hsum
  have hadm : IsAdmissible (2 * j + 4) ((2 * j + 4) :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hle m hm; exact ⟨h1, by omega⟩
    · rw [List.sum_cons, show (2 * j + 4 - 1) / 2 = j + 1 by omega]; nlinarith
  obtain ⟨F, cs, hF, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * j + 4)) (by omega) (Fintype.card_fin _) hadm).even
      (by rw [Fintype.card_fin]; exact ⟨j + 2, by ring⟩)
  rcases cs with _ | ⟨C, D0⟩
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨hClen, hD0⟩ := hlen
  obtain ⟨cs', hD', hlen'⟩ := odd5_step hF hD (by rw [hClen, Fintype.card_fin]) hD0
  rw [Fintype.card_fin, show (2 * j + 4) / 2 = j + 2 by omega] at hlen'
  have hW : Fintype.card (Option (Fin (2 * j + 4))) = 2 * j + 5 := by
    rw [Fintype.card_option, Fintype.card_fin]
  exact (MDecomp.of_odd (by rw [hW]; exact ⟨j + 2, by ring⟩) hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)

/-- **V Lemma 22** (`nEvenNoHamMany5s`). If `n` is even, Theorem 1 holds below `n`, and
`(M, 5^{n-2})` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 5^{n-2})`-decomposition. (V assumes `n ≥ 16`; `n ≥ 6` suffices here.) -/
theorem nEvenNoHamMany5s {n : ℕ} (hIH : IndHyp n) (hn : Even n) (h6 : 6 ≤ n) {M : List ℕ}
    (hA : IsAncestor n (M ++ List.replicate (n - 2) 5)) (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate (n - 2) 5) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 6 := ⟨(n - 6) / 2, by have := Nat.even_iff.1 hn; omega⟩
  rw [show 2 * j + 6 - 2 = 2 * j + 4 by omega] at hA ⊢
  have hle := entries_le_of hA (fun m hm => List.mem_append_left _ hm) hM
    (Or.inr (List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩)))
  have hsum := hA.1.2
  rw [show (2 * j + 6 - 1) / 2 = j + 2 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, smul_eq_mul] at hsum
  have hadm : IsAdmissible (2 * j + 4) ((2 * j + 4) :: (2 * j + 4) :: (2 * j + 4) :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | rfl | hm
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := hle m hm; exact ⟨h1, by omega⟩
    · rw [List.sum_cons, List.sum_cons, List.sum_cons,
        show (2 * j + 4 - 1) / 2 = j + 1 by omega]
      nlinarith
  obtain ⟨F, cs, hF, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * j + 4)) (by omega) (Fintype.card_fin _) hadm).even
      (by rw [Fintype.card_fin]; exact ⟨j + 2, by ring⟩)
  rcases cs with _ | ⟨C1, _ | ⟨C2, _ | ⟨C3, D0⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨h1, h2, h3, hD0⟩ := hlen
  obtain ⟨F', cs', hF', hD', hlen'⟩ := even5_step hF hD (by rw [h1, Fintype.card_fin])
    (by rw [h2, Fintype.card_fin]) (by rw [h3, Fintype.card_fin]) hD0
  rw [Fintype.card_fin] at hlen'
  have hW : Fintype.card (Fin (2 * j + 4) ⊕ Bool) = 2 * j + 6 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  exact (MDecomp.of_even (by rw [hW]; exact ⟨j + 3, by ring⟩) hF' hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)

end Alspach.Z345
