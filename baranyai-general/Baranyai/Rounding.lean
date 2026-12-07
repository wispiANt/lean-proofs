/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
Modified 2026-12-07 by wispiANt: three files assembled into one (unused parts of MaxFlowMinCut removed,
namespace Contrib.MaxFlowMinCut renamed Baranyai.MaxFlowMinCut) and ported to Lean v4.35.0-rc2
-/
module

public import Mathlib

/-!
# Matrix rounding (Baranyai's rounding lemma)

One file assembled from three Apache-2.0 files by Juan Pablo Traverso Gianini:
- LeanPool/MaxFlowMinCut.lean of github.com/jtraverso/dross-fractional-triangle-decomposition
  @7720b7b591e606d5a56f1d935d8be650dcbf6c6f (Palomar PALOMAR-2026-10-15-000008), with the
  real-valued maximum-flow existence and max-flow/min-cut results omitted. That file credits
  Traverso Gianini's Contrib/MaxFlowMinCut.lean in jtraverso/erdos-81-chordal-clique-partitions
  @b3423f3e8c8db7c2d1b279673293ef3079faf903, under
  preprints/PAPER_III/05_formalization/lean_v1.4_freeze/;
- BaranyaiLib/IntegralFlow.lean and BaranyaiLib/Rounding.lean of
  github.com/jtraverso/baranyai-theorem @0ff6d6f4005b0b68114e0b99e6d342742918b629. The integral
  maximum-flow argument is Ford–Fulkerson with unit augmentations.
The license text is the repository root LICENSE (Apache-2.0).
-/

@[expose] public section


namespace Baranyai.MaxFlowMinCut
section NodupChain

open List

/-- If `x` occurs at least twice in `l`, split `l` around the two occurrences. -/
private theorem dup_decomp {α : Type*} {x : α} {l : List α}
    (h : List.Duplicate x l) : ∃ A B C, l = A ++ x :: (B ++ x :: C) := by
  induction h with
  | @cons_mem l hx =>
      obtain ⟨B, C, rfl⟩ := List.append_of_mem hx
      exact ⟨[], B, C, rfl⟩
  | @cons_duplicate y l hd ih =>
      obtain ⟨A, B, C, rfl⟩ := ih
      exact ⟨y :: A, B, C, rfl⟩

/-- Splicing out the loop between two occurrences of `x` preserves the chain property. -/
private theorem chain_splice {α : Type*} {R : α → α → Prop} {x : α} {A B C : List α}
    (h : List.IsChain R (A ++ x :: (B ++ x :: C))) : List.IsChain R (A ++ x :: C) := by
  rw [isChain_split] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [← cons_append, isChain_split] at h2
  exact h2.2

/-- Core strong-induction lemma: any nonempty chain list has a `Nodup` chain sublist with the
same first and last elements. -/
private theorem nodup_chain_core {α : Type*} {R : α → α → Prop} :
    ∀ (n : ℕ) (l : List α), l.length ≤ n → l ≠ [] → l.IsChain R →
      ∃ l', l' ≠ [] ∧ l'.IsChain R ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧ l'.Nodup := by
  intro n
  induction n with
  | zero =>
      intro l hlen hne _
      exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)) hne
  | succ n ih =>
      intro l hlen hne hchain
      by_cases hnd : l.Nodup
      · exact ⟨l, hne, hchain, rfl, rfl, hnd⟩
      · obtain ⟨x, hx⟩ := (exists_duplicate_iff_not_nodup).mpr hnd
        obtain ⟨A, B, C, rfl⟩ := dup_decomp hx
        -- The spliced list `A ++ x :: C`.
        have hchain' : List.IsChain R (A ++ x :: C) := chain_splice hchain
        have hne' : (A ++ x :: C) ≠ [] := by cases A <;> simp
        -- head? is preserved.
        have hhead : (A ++ x :: C).head? = (A ++ x :: (B ++ x :: C)).head? := by
          cases A <;> rfl
        -- getLast? is preserved: both equal `getLast? (x :: C)`.
        have hlast : (A ++ x :: C).getLast? = (A ++ x :: (B ++ x :: C)).getLast? := by
          have e1 : (A ++ x :: C).getLast? = (x :: C).getLast? := getLast?_append_cons A x C
          have e2 : (A ++ x :: (B ++ x :: C)).getLast? = (x :: C).getLast? := by
            rw [getLast?_append_cons]
            rw [show (x :: (B ++ x :: C)) = (x :: B) ++ x :: C from by rw [cons_append]]
            rw [getLast?_append_cons]
          rw [e1, e2]
        -- length strictly decreased, so ≤ n.
        have hlen' : (A ++ x :: C).length ≤ n := by
          simp only [List.length_append, List.length_cons] at hlen ⊢
          omega
        obtain ⟨l', hl'ne, hl'chain, hl'head, hl'last, hl'nodup⟩ := ih _ hlen' hne' hchain'
        exact ⟨l', hl'ne, hl'chain, hl'head.trans hhead, hl'last.trans hlast, hl'nodup⟩

/-- From a reflexive-transitive-closure path between two DISTINCT points, extract a simple
(duplicate-free) chain list from `s` to `t`. -/
theorem exists_nodup_chain {α : Type*} {R : α → α → Prop} {s t : α}
    (h : Relation.ReflTransGen R s t) (_hst : s ≠ t) :
    ∃ l : List α, l.IsChain R ∧ l.head? = some s ∧ l.getLast? = some t ∧ l.Nodup := by
  obtain ⟨l, hlne, hlchain, hlhead, hllast⟩ :=
    List.exists_isChain_ne_nil_of_relationReflTransGen h
  obtain ⟨l', _, hl'chain, hl'head, hl'last, hl'nodup⟩ :=
    nodup_chain_core l.length l le_rfl hlne hlchain
  refine ⟨l', hl'chain, ?_, ?_, hl'nodup⟩
  · rw [hl'head, List.head?_eq_some_head hlne, hlhead]
  · rw [hl'last, List.getLast?_eq_some_getLast hlne, hllast]

end NodupChain

/-! ## Edge sets of simple paths and their degree balance -/

section PathBalance

open Finset

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The set of consecutive directed pairs (edges) of a list. -/
def pairs (l : List N) : Finset (N × N) := (l.zip l.tail).toFinset

omit [Fintype N] in
/-- Master characterization of edge membership via `getElem?` indices. -/
private theorem mem_pairs_iff' (l : List N) {u v : N} :
    (u, v) ∈ pairs l ↔ ∃ i : ℕ, l[i]? = some u ∧ l[i + 1]? = some v := by
  unfold pairs
  rw [List.mem_toFinset, List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [List.getElem?_zip_eq_some] at hi
    obtain ⟨h1, h2⟩ := hi
    exact ⟨i, h1, by rw [List.getElem?_tail] at h2; exact h2⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨i, ?_⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨h1, by rw [List.getElem?_tail]; exact h2⟩

omit [Fintype N] in
/-- Membership in `pairs` means the two nodes are consecutive. -/
theorem mem_pairs_iff (l : List N) {u v : N} :
    (u, v) ∈ pairs l ↔ (u, v) ∈ l.zip l.tail := by
  unfold pairs
  rw [List.mem_toFinset]

omit [Fintype N] in
/-- In a duplicate-free list, no directed edge and its reverse both occur (no 2-cycle). -/
theorem pairs_antisymm (l : List N) (hnd : l.Nodup) {u v : N}
    (h : (u, v) ∈ pairs l) : (v, u) ∉ pairs l := by
  rw [mem_pairs_iff'] at h
  rw [mem_pairs_iff']
  rintro ⟨j, hj1, hj2⟩
  obtain ⟨i, hi1, hi2⟩ := h
  rw [List.getElem?_eq_some_iff] at hi1 hi2 hj1 hj2
  obtain ⟨hib, hie⟩ := hi1
  obtain ⟨hib2, hie2⟩ := hi2
  obtain ⟨hjb, hje⟩ := hj1
  obtain ⟨hjb2, hje2⟩ := hj2
  -- l[i] = u, l[i+1] = v, l[j] = v, l[j+1] = u
  -- from l[i+1] = v = l[j]: i+1 = j; from l[j+1] = u = l[i]: j+1 = i
  have e1 : i + 1 = j := hnd.getElem_inj_iff.mp (by rw [hie2, hje])
  have e2 : j + 1 = i := hnd.getElem_inj_iff.mp (by rw [hje2, hie])
  omega

omit [Fintype N] in
/-- An edge of `pairs l` relates its endpoints under any relation the list is a chain for. -/
theorem pairs_rel {R : N → N → Prop} (l : List N) (hc : l.IsChain R)
    {u v : N} (h : (u, v) ∈ pairs l) : R u v := by
  rw [mem_pairs_iff'] at h
  obtain ⟨i, h1, h2⟩ := h
  rw [List.getElem?_eq_some_iff] at h1 h2
  obtain ⟨hib, hie⟩ := h1
  obtain ⟨hib2, hie2⟩ := h2
  have := List.isChain_iff_getElem.mp hc i hib2
  rw [hie, hie2] at this
  exact this

/-- Out-neighbour predicate: `u` sits at a non-final position. -/
def POut (l : List N) (u : N) : Prop := ∃ i : ℕ, i + 1 < l.length ∧ l[i]? = some u
/-- In-neighbour predicate: `u` sits at a non-initial position. -/
def PIn (l : List N) (u : N) : Prop := ∃ i : ℕ, i + 1 < l.length ∧ l[i + 1]? = some u

instance (l : List N) (u : N) : Decidable (POut l u) :=
  decidable_of_iff (∃ i ∈ Finset.range l.length, i + 1 < l.length ∧ l[i]? = some u) (by
    unfold POut; simp only [Finset.mem_range]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h1, h2⟩ => ⟨i, by omega, h1, h2⟩⟩)
instance (l : List N) (u : N) : Decidable (PIn l u) :=
  decidable_of_iff (∃ i ∈ Finset.range l.length, i + 1 < l.length ∧ l[i + 1]? = some u) (by
    unfold PIn; simp only [Finset.mem_range]
    exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h1, h2⟩ => ⟨i, by omega, h1, h2⟩⟩)

private theorem out_card (l : List N) (hnd : l.Nodup) (u : N) :
    (univ.filter (fun v => (u, v) ∈ pairs l)).card = if POut l u then 1 else 0 := by
  by_cases hP : POut l u
  · rw [ite_eq_left hP]
    obtain ⟨i, hilt, hiu⟩ := hP
    have hi1 : i + 1 < l.length := hilt
    -- successor value
    set v0 := l[i + 1] with hv0
    rw [Finset.card_eq_one]
    refine ⟨v0, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_pairs_iff']
      exact ⟨i, hiu, by rw [List.getElem?_eq_some_iff]; exact ⟨hi1, rfl⟩⟩
    · intro v hv
      rw [Finset.mem_filter, mem_pairs_iff'] at hv
      obtain ⟨_, j, hj1, hj2⟩ := hv
      rw [List.getElem?_eq_some_iff] at hiu hj1
      obtain ⟨hib, hie⟩ := hiu
      obtain ⟨hjb, hje⟩ := hj1
      have : j = i := hnd.getElem_inj_iff.mp (by rw [hje, hie])
      subst this
      rw [List.getElem?_eq_some_iff] at hj2
      obtain ⟨_, hjv⟩ := hj2
      rw [hv0, ← hjv]
  · rw [ite_eq_right hP]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rw [mem_pairs_iff']
    rintro ⟨i, hiu, hiv⟩
    apply hP
    rw [List.getElem?_eq_some_iff] at hiv
    obtain ⟨hib, _⟩ := hiv
    exact ⟨i, hib, hiu⟩

private theorem in_card (l : List N) (hnd : l.Nodup) (u : N) :
    (univ.filter (fun v => (v, u) ∈ pairs l)).card = if PIn l u then 1 else 0 := by
  by_cases hP : PIn l u
  · rw [ite_eq_left hP]
    obtain ⟨i, hilt, hiu⟩ := hP
    have hi0 : i < l.length := by omega
    set v0 := l[i] with hv0
    rw [Finset.card_eq_one]
    refine ⟨v0, ?_⟩
    rw [Finset.eq_singleton_iff_unique_mem]
    constructor
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_pairs_iff']
      exact ⟨i, by rw [List.getElem?_eq_some_iff]; exact ⟨hi0, rfl⟩, hiu⟩
    · intro v hv
      rw [Finset.mem_filter, mem_pairs_iff'] at hv
      obtain ⟨_, j, hj1, hj2⟩ := hv
      rw [List.getElem?_eq_some_iff] at hiu hj2
      obtain ⟨hib, hie⟩ := hiu
      obtain ⟨hjb, hje⟩ := hj2
      have : j + 1 = i + 1 := hnd.getElem_inj_iff.mp (by rw [hje, hie])
      have hji : j = i := by omega
      subst hji
      rw [List.getElem?_eq_some_iff] at hj1
      obtain ⟨_, hjv⟩ := hj1
      rw [hv0, ← hjv]
  · rw [ite_eq_right hP]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _
    rw [mem_pairs_iff']
    rintro ⟨i, hiv, hiu⟩
    apply hP
    obtain ⟨hi1, _⟩ := List.getElem?_eq_some_iff.mp hiu
    exact ⟨i, hi1, hiu⟩

omit [Fintype N] [DecidableEq N] in
/-- `POut` is equivalent to: `u` occurs and is not the last element. -/
private theorem pout_iff (l : List N) (hnd : l.Nodup) (u : N) :
    POut l u ↔ (u ∈ l ∧ l.getLast? ≠ some u) := by
  constructor
  · rintro ⟨i, hilt, hiu⟩
    have hmem : u ∈ l := List.mem_iff_getElem?.mpr ⟨i, hiu⟩
    refine ⟨hmem, ?_⟩
    intro hlast
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getElem?_eq_some_iff] at hiu hlast
    obtain ⟨hib, hie⟩ := hiu
    obtain ⟨hlb, hle⟩ := hlast
    have : i = l.length - 1 := hnd.getElem_inj_iff.mp (by rw [hie, hle])
    omega
  · rintro ⟨hmem, hlast⟩
    rw [List.mem_iff_getElem?] at hmem
    obtain ⟨i, hiu⟩ := hmem
    rw [List.getElem?_eq_some_iff] at hiu
    obtain ⟨hib, hie⟩ := hiu
    refine ⟨i, ?_, by rw [List.getElem?_eq_some_iff]; exact ⟨hib, hie⟩⟩
    -- i ≠ length-1 since otherwise it's the last element
    by_contra hcon
    push Not at hcon
    have hi : i = l.length - 1 := by omega
    apply hlast
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff]
    subst hi
    exact ⟨by omega, hie⟩

omit [Fintype N] [DecidableEq N] in
/-- `PIn` is equivalent to: `u` occurs and is not the first element. -/
private theorem pin_iff (l : List N) (hnd : l.Nodup) (u : N) :
    PIn l u ↔ (u ∈ l ∧ l.head? ≠ some u) := by
  constructor
  · rintro ⟨i, hilt, hiu⟩
    have hmem : u ∈ l := List.mem_iff_getElem?.mpr ⟨i + 1, hiu⟩
    refine ⟨hmem, ?_⟩
    intro hhead
    rw [List.head?_eq_getElem?] at hhead
    rw [List.getElem?_eq_some_iff] at hiu hhead
    obtain ⟨hib, hie⟩ := hiu
    obtain ⟨hhb, hhe⟩ := hhead
    have : i + 1 = 0 := hnd.getElem_inj_iff.mp (by rw [hie, hhe])
    omega
  · rintro ⟨hmem, hhead⟩
    rw [List.mem_iff_getElem?] at hmem
    obtain ⟨j, hju⟩ := hmem
    rw [List.getElem?_eq_some_iff] at hju
    obtain ⟨hjb, hje⟩ := hju
    -- j ≠ 0
    have hj0 : j ≠ 0 := by
      intro h0
      apply hhead
      rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff]
      subst h0
      exact ⟨by omega, hje⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact ⟨i, by omega, by rw [List.getElem?_eq_some_iff]; exact ⟨hjb, hje⟩⟩

/-- Degree balance: along a duplicate-free list, every node has out-degree minus in-degree equal
to `1` at the head, `-1` at the last element, and `0` elsewhere. -/
theorem degree_balance (l : List N) (hnd : l.Nodup) (u : N) :
    (∑ v, (if (u, v) ∈ pairs l then (1 : ℝ) else 0))
      - (∑ v, if (v, u) ∈ pairs l then (1 : ℝ) else 0)
    = (if l.head? = some u then (1 : ℝ) else 0) - (if l.getLast? = some u then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole, Finset.sum_boole]
  rw [out_card l hnd u, in_card l hnd u]
  simp only [pout_iff l hnd u, pin_iff l hnd u]
  -- Now everything is in terms of membership and head?/getLast?
  by_cases hmem : u ∈ l
  · -- u ∈ l
    have hne : l ≠ [] := by rintro rfl; simp at hmem
    by_cases hhead : l.head? = some u <;> by_cases hlast : l.getLast? = some u <;>
      simp [hmem, hhead, hlast]
  · -- u ∉ l : head? and getLast? cannot be some u
    have h1 : l.head? ≠ some u := by
      intro h; exact hmem (List.mem_of_mem_head? h)
    have h2 : l.getLast? ≠ some u := by
      intro h; exact hmem (List.mem_of_mem_getLast? h)
    simp [hmem, h1, h2]

end PathBalance

/-! ## Networks, flows, cuts and weak duality -/

section Network

open Finset

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A finite s–t network: capacities (assumed nonnegative) with distinct source and sink. -/
structure Network (N : Type*) [Fintype N] [DecidableEq N] where
  /-- The capacity assigned to each ordered pair of vertices. -/
  cap : N → N → ℝ
  capNonneg : ∀ u v, 0 ≤ cap u v
  /-- The source vertex. -/
  s : N
  /-- The sink vertex. -/
  t : N
  st : s ≠ t

/-- A feasible flow on a network. -/
structure Flow (Net : Network N) where
  /-- The signed flow on each ordered pair of vertices. -/
  f : N → N → ℝ
  skew : ∀ u v, f u v = - f v u
  capacitated : ∀ u v, f u v ≤ Net.cap u v
  conserved : ∀ u, u ≠ Net.s → u ≠ Net.t → ∑ v, f u v = 0

/-- The value of a flow: net flow out of the source. -/
def Flow.value {Net : Network N} (F : Flow Net) : ℝ := ∑ v, F.f Net.s v

/-- An s–t cut: a set of nodes containing the source but not the sink. -/
structure Cut (Net : Network N) where
  /-- The source side of the cut. -/
  S : Finset N
  hs : Net.s ∈ S
  ht : Net.t ∉ S

/-- The capacity of a cut: total capacity of edges leaving `S`. -/
def Cut.capacity {Net : Network N} (C : Cut Net) : ℝ :=
  ∑ u ∈ C.S, ∑ v ∈ (Finset.univ \ C.S), Net.cap u v

/-- The flow across a cut equals the value of the flow. -/
lemma Flow.value_eq_flow_across {Net : Network N} (F : Flow Net) (C : Cut Net) :
    F.value = ∑ u ∈ C.S, ∑ v ∈ (Finset.univ \ C.S), F.f u v := by
  -- Σ_{u∈S} Σ_{v∈univ} f u v  =  value (only s contributes; internal nodes conserved, t∉S)
  have hfull : ∑ u ∈ C.S, ∑ v, F.f u v = F.value := by
    rw [Finset.sum_eq_single Net.s]
    · rfl
    · intro u huS hune
      exact F.conserved u hune (by rintro rfl; exact C.ht huS)
    · intro h; exact absurd C.hs h
  -- split the inner full sum over v into v∈S and v∉S
  have hsplit : ∀ u, ∑ v, F.f u v
      = (∑ v ∈ C.S, F.f u v) + ∑ v ∈ (Finset.univ \ C.S), F.f u v := by
    intro u
    rw [← Finset.sum_add_sum_compl C.S (F.f u), Finset.compl_eq_univ_sdiff]
  -- the S×S block vanishes by skew symmetry: D = -D ⇒ D = 0
  have hdiag : ∑ u ∈ C.S, ∑ v ∈ C.S, F.f u v = 0 := by
    have e1 : ∑ u ∈ C.S, ∑ v ∈ C.S, F.f u v
            = ∑ u ∈ C.S, ∑ v ∈ C.S, (- F.f v u) := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      exact F.skew u v
    have e2 : ∑ u ∈ C.S, ∑ v ∈ C.S, (- F.f v u)
            = - ∑ u ∈ C.S, ∑ v ∈ C.S, F.f v u := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_neg_distrib]
    have e3 : ∑ u ∈ C.S, ∑ v ∈ C.S, F.f v u
            = ∑ u ∈ C.S, ∑ v ∈ C.S, F.f u v := Finset.sum_comm
    linarith [e1, e2, e3]
  calc F.value = ∑ u ∈ C.S, ∑ v, F.f u v := hfull.symm
    _ = ∑ u ∈ C.S, ((∑ v ∈ C.S, F.f u v) + ∑ v ∈ (Finset.univ \ C.S), F.f u v) := by
          apply Finset.sum_congr rfl; intro u _; rw [hsplit u]
    _ = (∑ u ∈ C.S, ∑ v ∈ C.S, F.f u v)
          + ∑ u ∈ C.S, ∑ v ∈ (Finset.univ \ C.S), F.f u v := by rw [Finset.sum_add_distrib]
    _ = ∑ u ∈ C.S, ∑ v ∈ (Finset.univ \ C.S), F.f u v := by rw [hdiag]; ring

/-- **Weak duality.** Every flow value is bounded by every cut capacity. -/
theorem value_le_capacity {Net : Network N} (F : Flow Net) (C : Cut Net) :
    F.value ≤ C.capacity := by
  rw [F.value_eq_flow_across C]
  unfold Cut.capacity
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  exact F.capacitated u v

/-! ## Residual reachability -/

/-- Residual step: there is spare capacity on the (skew) edge `u → v`. -/
def ResStep (Net : Network N) (F : Flow Net) (u v : N) : Prop :=
  0 < Net.cap u v - F.f u v

/-- Residual reachability from the source. -/
def Reaches (Net : Network N) (F : Flow Net) (v : N) : Prop :=
  Relation.ReflTransGen (ResStep Net F) Net.s v

open scoped Classical in
/-- The set of nodes reachable from `s` in the residual graph. -/
noncomputable def reachableSet {Net : Network N} (F : Flow Net) : Finset N :=
  {v | Reaches Net F v}.toFinset

open scoped Classical in
@[simp] lemma mem_reachableSet {Net : Network N} (F : Flow Net) (v : N) :
    v ∈ reachableSet F ↔ Reaches Net F v := by
  unfold reachableSet; rw [Set.mem_toFinset]; rfl

/-- **Saturated-cut value.** If every edge leaving `S` is saturated, then the flow
value equals the cut capacity. No augmenting paths — pure flow/cut accounting. -/
lemma saturated_cut_value {Net : Network N} (F : Flow Net) (S : Finset N)
    (hs : Net.s ∈ S) (ht : Net.t ∉ S)
    (hsat : ∀ u ∈ S, ∀ v ∉ S, F.f u v = Net.cap u v) :
    F.value = (⟨S, hs, ht⟩ : Cut Net).capacity := by
  rw [F.value_eq_flow_across ⟨S, hs, ht⟩]
  unfold Cut.capacity
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.mem_sdiff] at hv
  exact hsat u hu v hv.2

/-- **The residual-reachable set saturates its outgoing edges.** If a node `u` is
reachable and `v` is not, the edge `u → v` has no residual capacity, hence is saturated. -/
lemma reachable_saturates {Net : Network N} (F : Flow Net)
    {u v : N} (hu : u ∈ reachableSet F) (hv : v ∉ reachableSet F) :
    F.f u v = Net.cap u v := by
  have hnres : ¬ ResStep Net F u v := by
    intro hres
    apply hv
    rw [mem_reachableSet] at hu ⊢
    exact Relation.ReflTransGen.tail hu hres
  -- ¬ (0 < cap - f)  ⇒  cap ≤ f; with f ≤ cap ⇒ f = cap
  unfold ResStep at hnres
  have h1 : Net.cap u v - F.f u v ≤ 0 := not_lt.mp hnres
  have h2 : F.f u v ≤ Net.cap u v := F.capacitated u v
  linarith

/-! ## Augmenting paths -/

/-- **Augmenting edge-set kernel.** If the sink is residual-reachable, a
simple residual `s→t` path yields a finite set `P` of directed residual edges with a uniform slack
`δ > 0`, no 2-cycles, and unit `s`-to-`t` degree balance (source has net out-degree `+1`, sink
`−1`, every other node balanced). This is pure path combinatorics — no flow content. -/
theorem augEdges_exists {Net : Network N} (F : Flow Net) (hreach : Reaches Net F Net.t) :
    ∃ (P : Finset (N × N)) (δ : ℝ), 0 < δ ∧
      (∀ p ∈ P, δ ≤ Net.cap p.1 p.2 - F.f p.1 p.2) ∧
      (∀ u v, (u, v) ∈ P → (v, u) ∉ P) ∧
      (∀ u, (∑ v, (if (u, v) ∈ P then (1 : ℝ) else 0))
              - (∑ v, if (v, u) ∈ P then (1 : ℝ) else 0)
            = (if u = Net.s then 1 else 0) - (if u = Net.t then 1 else 0)) := by
  -- (A) simple residual s→t path
  obtain ⟨l, hchain, hhead, hlast, hnd⟩ := exists_nodup_chain hreach Net.st
  set P := pairs l with hP
  -- l has ≥ 2 elements, so P is nonempty
  have hl2 : l.zip l.tail ≠ [] := by
    intro he
    -- zip empty ⇒ l.tail = [] ⇒ l = [] or singleton ⇒ head = last ⇒ s = t
    have htail : l.tail = [] := by
      cases l with
      | nil => simp_all
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b t' => simp [List.zip_cons_cons] at he
    have : l.length ≤ 1 := by
      cases l with
      | nil => simp
      | cons a t => simp only [List.tail_cons] at htail; simp [htail]
    interval_cases h : l.length
    · exact absurd (List.length_eq_zero_iff.mp h ▸ hhead) (by simp)
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      simp only [List.head?_cons, List.getLast?_singleton] at hhead hlast
      exact Net.st (by rw [← Option.some_inj.mp hhead, ← Option.some_inj.mp hlast])
  have hPne : P.Nonempty := by
    rw [hP, pairs]
    obtain ⟨e, es, hz⟩ := List.exists_cons_of_ne_nil hl2
    rw [hz]; exact ⟨e, by simp⟩
  -- every edge of P is a residual edge
  have hpos : ∀ p ∈ P, 0 < Net.cap p.1 p.2 - F.f p.1 p.2 := by
    intro p hp
    have hr : ResStep Net F p.1 p.2 :=
      pairs_rel l hchain (u := p.1) (v := p.2) (by rw [← hP]; simpa using hp)
    exact hr
  refine ⟨P, P.inf' hPne (fun p => Net.cap p.1 p.2 - F.f p.1 p.2), ?_, ?_, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]; exact hpos
  · intro p hp; exact Finset.inf'_le _ hp
  · intro u v huv; exact pairs_antisymm l hnd huv
  · intro u
    have hb := degree_balance l hnd u
    rw [hP, hb, hhead, hlast]
    simp only [Option.some.injEq, eq_comm]

end Network

end Baranyai.MaxFlowMinCut

namespace Baranyai

open Baranyai.MaxFlowMinCut Finset

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Unit augmentation of an integral flow that still has an augmenting path. -/
theorem integral_augment {Net : Network N} (c : N → N → ℤ)
    (hc : ∀ u v, Net.cap u v = c u v) (F : Flow Net) (g : N → N → ℤ)
    (hg : ∀ u v, F.f u v = g u v) (hreach : Reaches Net F Net.t) :
    ∃ (F' : Flow Net) (g' : N → N → ℤ), (∀ u v, F'.f u v = g' u v) ∧
      F'.value = F.value + 1 := by
  obtain ⟨P, δ, hδ, hres, hanti, hbal⟩ := augEdges_exists F hreach
  set push : N → N → ℤ :=
    fun u v => (if (u, v) ∈ P then 1 else 0) - (if (v, u) ∈ P then 1 else 0) with hpush
  have hrowsum : ∀ u, ∑ v, (push u v : ℝ)
      = (if u = Net.s then 1 else 0) - (if u = Net.t then 1 else 0) := by
    intro u
    simp only [hpush]
    push_cast
    rw [Finset.sum_sub_distrib]
    exact hbal u
  have cap' : ∀ u v, F.f u v + push u v ≤ Net.cap u v := by
    intro u v
    rw [hg, hc]
    simp only [hpush]
    by_cases huv : (u, v) ∈ P
    · have hvu : (v, u) ∉ P := hanti u v huv
      simp only [huv, hvu, ite_true, ite_false]
      have h1 := hres (u, v) huv
      simp only at h1
      rw [hg, hc] at h1
      have h2 : (0 : ℝ) < ((c u v - g u v : ℤ) : ℝ) := by push_cast; linarith
      have h3 : (0 : ℤ) < c u v - g u v := by exact_mod_cast h2
      exact_mod_cast (by push_cast; omega : g u v + ((1 : ℤ) - 0) ≤ c u v)
    · have hle : F.f u v ≤ Net.cap u v := F.capacitated u v
      rw [hg, hc] at hle
      have hle' : g u v ≤ c u v := by exact_mod_cast hle
      by_cases hvu : (v, u) ∈ P
      · simp only [huv, hvu, ite_true, ite_false]
        exact_mod_cast (by omega : g u v + ((0 : ℤ) - 1) ≤ c u v)
      · simp only [huv, hvu, ite_false]
        exact_mod_cast (by omega : g u v + ((0 : ℤ) - 0) ≤ c u v)
  have cons' : ∀ u, u ≠ Net.s → u ≠ Net.t → ∑ v, (F.f u v + push u v) = 0 := by
    intro u hus hut
    rw [Finset.sum_add_distrib, F.conserved u hus hut, hrowsum u]
    simp [hus, hut]
  let F' : Flow Net :=
    { f := fun u v => F.f u v + push u v
      skew := by
        intro u v; rw [F.skew u v]; simp only [hpush]; push_cast; ring
      capacitated := cap'
      conserved := cons' }
  refine ⟨F', fun u v => g u v + push u v, fun u v => ?_, ?_⟩
  · change F.f u v + (push u v : ℝ) = _
    rw [hg]; push_cast; ring
  · change ∑ v, (F.f Net.s v + (push Net.s v : ℝ)) = F.value + 1
    rw [Finset.sum_add_distrib, hrowsum Net.s, ite_eq_left rfl, ite_eq_right Net.st]
    simp only [Flow.value]
    ring

/-- **Integrality of maximum flows.** A network with integer capacities has an integer-valued
flow whose value is at least that of every flow. -/
theorem exists_integral_maxflow (Net : Network N) (c : N → N → ℤ)
    (hc : ∀ u v, Net.cap u v = c u v) :
    ∃ (F : Flow Net) (g : N → N → ℤ), (∀ u v, F.f u v = g u v) ∧
      ∀ F' : Flow Net, F'.value ≤ F.value := by
  classical
  let C0 : Cut Net := ⟨{Net.s}, by simp, by simp [Net.st.symm]⟩
  let Pr : ℤ → Prop := fun z =>
    ∃ (F : Flow Net) (g : N → N → ℤ), (∀ u v, F.f u v = g u v) ∧ F.value = z
  have hbdd : ∃ ub : ℤ, ∀ z, Pr z → z ≤ ub := by
    refine ⟨⌈C0.capacity⌉, fun z ⟨F, g, _, hv⟩ => ?_⟩
    have := value_le_capacity F C0
    rw [hv] at this
    exact Int.cast_le.mp (this.trans (Int.le_ceil _))
  have hex : ∃ z, Pr z := by
    refine ⟨0, ⟨fun _ _ => 0, fun _ _ => by simp, fun u v => by simpa using Net.capNonneg u v,
      fun _ _ _ => by simp⟩, fun _ _ => 0, fun _ _ => by simp, ?_⟩
    simp [Flow.value]
  obtain ⟨z0, ⟨F, g, hg, hv⟩, hmax⟩ := Int.exists_greatest_of_bdd hbdd hex
  refine ⟨F, g, hg, ?_⟩
  have ht : Net.t ∉ reachableSet F := by
    rw [mem_reachableSet]
    intro hreach
    obtain ⟨F', g', hg', hv'⟩ := integral_augment c hc F g hg hreach
    have h1 := hmax (z0 + 1) ⟨F', g', hg', by rw [hv', hv]; push_cast; ring⟩
    omega
  have hs : Net.s ∈ reachableSet F := by
    rw [mem_reachableSet]; exact Relation.ReflTransGen.refl
  have hval := saturated_cut_value F (reachableSet F) hs ht
    (fun u hu v hv => reachable_saturates F hu hv)
  intro F'
  rw [hval]
  exact value_le_capacity F' _

section Transport

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Integer capacities of the transportation network `s → rows → columns → t`. -/
def tCap (u : α → β → ℤ) (R : α → ℤ) (C : β → ℤ) :
    Unit ⊕ Unit ⊕ α ⊕ β → Unit ⊕ Unit ⊕ α ⊕ β → ℤ
  | .inl _, .inr (.inr (.inl i)) => R i
  | .inr (.inr (.inl i)), .inr (.inr (.inr j)) => u i j
  | .inr (.inr (.inr j)), .inr (.inl _) => C j
  | _, _ => 0

/-- Forward part of the real flow given by a real matrix. -/
def tFwd (a : α → β → ℝ) (R : α → ℤ) (C : β → ℤ) :
    Unit ⊕ Unit ⊕ α ⊕ β → Unit ⊕ Unit ⊕ α ⊕ β → ℝ
  | .inl _, .inr (.inr (.inl i)) => R i
  | .inr (.inr (.inl i)), .inr (.inr (.inr j)) => a i j
  | .inr (.inr (.inr j)), .inr (.inl _) => C j
  | _, _ => 0

/-- **Integral transportation.** A nonnegative real matrix with entrywise integer upper bounds
and integer row and column sums can be replaced by an integer matrix with the same bounds and
the same row and column sums. -/
theorem transport_integral (a : α → β → ℝ) (u : α → β → ℤ)
    (hau : ∀ i j, 0 ≤ a i j ∧ a i j ≤ u i j) (R : α → ℤ) (C : β → ℤ)
    (hR : ∀ i, ∑ j, a i j = R i) (hC : ∀ j, ∑ i, a i j = C j) :
    ∃ e : α → β → ℤ, (∀ i j, 0 ≤ e i j ∧ e i j ≤ u i j) ∧
      (∀ i, ∑ j, e i j = R i) ∧ ∀ j, ∑ i, e i j = C j := by
  classical
  have hR0 : ∀ i, 0 ≤ R i := fun i => by
    have : (0 : ℝ) ≤ R i := by rw [← hR]; exact Finset.sum_nonneg fun j _ => (hau i j).1
    exact_mod_cast this
  have hC0 : ∀ j, 0 ≤ C j := fun j => by
    have : (0 : ℝ) ≤ C j := by rw [← hC]; exact Finset.sum_nonneg fun i _ => (hau i j).1
    exact_mod_cast this
  have hu0 : ∀ i j, 0 ≤ u i j := fun i j => by
    have := (hau i j).1.trans (hau i j).2
    exact_mod_cast this
  have hcap0 : ∀ x y, 0 ≤ tCap u R C x y := by
    intro x y
    rcases x with _ | _ | i | j <;> rcases y with _ | _ | i' | j' <;>
      simp [tCap, hR0, hC0, hu0]
  let Net : Network (Unit ⊕ Unit ⊕ α ⊕ β) :=
    { cap := fun x y => tCap u R C x y
      capNonneg := fun x y => by exact_mod_cast hcap0 x y
      s := .inl ()
      t := .inr (.inl ())
      st := by simp }
  have hfwd0 : ∀ x y, 0 ≤ tFwd a R C x y := by
    intro x y
    rcases x with _ | _ | i | j <;> rcases y with _ | _ | i' | j' <;>
      simp [tFwd, hR0, hC0, (hau _ _).1]
  have hfwdc : ∀ x y, tFwd a R C x y ≤ tCap u R C x y := by
    intro x y
    rcases x with _ | _ | i | j <;> rcases y with _ | _ | i' | j' <;>
      simp [tFwd, tCap, (hau _ _).2]
  let F0 : Flow Net :=
    { f := fun x y => tFwd a R C x y - tFwd a R C y x
      skew := fun x y => by ring
      capacitated := fun x y => by
        change _ ≤ (tCap u R C x y : ℝ)
        linarith [hfwd0 y x, hfwdc x y]
      conserved := by
        intro x hxs hxt
        rcases x with _ | _ | i | j
        · exact absurd rfl hxs
        · exact absurd rfl hxt
        · simp [Fintype.sum_sum_type, tFwd, hR]
        · simp [Fintype.sum_sum_type, tFwd, hC] }
  have hF0 : F0.value = ∑ i, (R i : ℝ) := by
    simp [Flow.value, F0, Net, Fintype.sum_sum_type, tFwd]
  obtain ⟨F, g, hg, hmax⟩ := exists_integral_maxflow Net (tCap u R C) (fun _ _ => rfl)
  -- integer facts about `g`
  have gskew : ∀ x y, g x y = - g y x := by
    intro x y
    have := F.skew x y
    rw [hg, hg] at this
    exact_mod_cast this
  have gcap : ∀ x y, g x y ≤ tCap u R C x y := by
    intro x y
    have := F.capacitated x y
    rw [hg] at this
    have h' : (g x y : ℝ) ≤ (tCap u R C x y : ℝ) := this
    exact_mod_cast h'
  have gcons : ∀ x, x ≠ Net.s → x ≠ Net.t → ∑ y, g x y = 0 := by
    intro x h1 h2
    have := F.conserved x h1 h2
    simp only [hg] at this
    exact_mod_cast this
  have gzero : ∀ x y, tCap u R C x y = 0 → tCap u R C y x = 0 → g x y = 0 := by
    intro x y h1 h2
    have := gcap x y
    have := gcap y x
    have := gskew x y
    omega
  have gval : F.value = ∑ y, (g (.inl ()) y : ℝ) := by
    simp only [Flow.value, hg]; rfl
  -- the integer matrix
  refine ⟨fun i j => g (.inr (.inr (.inl i))) (.inr (.inr (.inr j))), ?_, ?_⟩
  · intro i j
    refine ⟨?_, gcap _ _⟩
    have h1 := gskew (.inr (.inr (.inl i))) (.inr (.inr (.inr j)))
    have h2 := gcap (.inr (.inr (.inr j))) (.inr (.inr (.inl i)))
    simp only [tCap] at h2
    dsimp only
    omega
  -- row sums
  have hrow : ∀ i, ∑ j, g (.inr (.inr (.inl i))) (.inr (.inr (.inr j))) =
      g (.inl ()) (.inr (.inr (.inl i))) := by
    intro i
    have h := gcons (.inr (.inr (.inl i))) (by simp [Net]) (by simp [Net])
    simp only [Fintype.sum_sum_type, Fintype.sum_unique] at h
    rw [gzero (.inr (.inr (.inl i))) (.inr (.inl ())) rfl rfl,
      Finset.sum_eq_zero (fun i' _ => gzero (.inr (.inr (.inl i))) (.inr (.inr (.inl i')))
        rfl rfl), gskew (.inr (.inr (.inl i))) (.inl ())] at h
    try simp only [PUnit.default_eq_unit] at h
    omega
  have hsrc : ∀ i, g (.inl ()) (.inr (.inr (.inl i))) ≤ R i := fun i => gcap _ _
  have hvalZ : ∑ i, R i ≤ ∑ i, g (.inl ()) (.inr (.inr (.inl i))) := by
    have hZ : ∑ y, g (.inl ()) y = ∑ i, g (.inl ()) (.inr (.inr (.inl i))) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      rw [gzero (.inl ()) (.inl ()) rfl rfl, gzero (.inl ()) (.inr (.inl ())) rfl rfl,
        Finset.sum_eq_zero (fun j _ => gzero (.inl ()) (.inr (.inr (.inr j))) rfl rfl)]
      simp
    have h := hmax F0
    rw [hF0, gval] at h
    have h' : ((∑ i, R i : ℤ) : ℝ) ≤ ((∑ y, g (.inl ()) y : ℤ) : ℝ) := by
      push_cast; exact h
    rw [hZ] at h'
    exact_mod_cast h'
  have hsat : ∀ i, g (.inl ()) (.inr (.inr (.inl i))) = R i := by
    have hle : ∑ i, (R i - g (.inl ()) (.inr (.inr (.inl i)))) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hsrc i))).mp
      (le_antisymm hle (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hsrc i)))
    intro i
    have := this i (Finset.mem_univ _)
    omega
  have hrow' : ∀ i, ∑ j, g (.inr (.inr (.inl i))) (.inr (.inr (.inr j))) = R i :=
    fun i => (hrow i).trans (hsat i)
  refine ⟨hrow', ?_⟩
  -- column sums
  have hcol : ∀ j, ∑ i, g (.inr (.inr (.inl i))) (.inr (.inr (.inr j))) =
      g (.inr (.inr (.inr j))) (.inr (.inl ())) := by
    intro j
    have h := gcons (.inr (.inr (.inr j))) (by simp [Net]) (by simp [Net])
    simp only [Fintype.sum_sum_type, Fintype.sum_unique] at h
    rw [gzero (.inr (.inr (.inr j))) (.inl ()) rfl rfl,
      Finset.sum_eq_zero (fun j' _ => gzero (.inr (.inr (.inr j))) (.inr (.inr (.inr j')))
        rfl rfl)] at h
    simp only [PUnit.default_eq_unit] at h
    have : ∑ i, g (.inr (.inr (.inr j))) (.inr (.inr (.inl i))) =
        - ∑ i, g (.inr (.inr (.inl i))) (.inr (.inr (.inr j))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => gskew _ _
    have e : g (.inr (.inr (.inr j))) (.inr (.inl PUnit.unit)) =
        g (.inr (.inr (.inr j))) (.inr (.inl ())) := rfl
    omega
  have hcolle : ∀ j, ∑ i, g (.inr (.inr (.inl i))) (.inr (.inr (.inr j))) ≤ C j := by
    intro j; rw [hcol]; exact gcap _ _
  have hRC : ∑ i, R i = ∑ j, C j := by
    have : ((∑ i, R i : ℤ) : ℝ) = ((∑ j, C j : ℤ) : ℝ) := by
      push_cast
      simp_rw [← hR, ← hC]
      exact Finset.sum_comm
    exact_mod_cast this
  have htot : ∑ j, ∑ i, g (.inr (.inr (.inl i))) (.inr (.inr (.inr j))) = ∑ j, C j := by
    rw [Finset.sum_comm, ← hRC]
    exact Finset.sum_congr rfl fun i _ => hrow' i
  have hle : ∑ j, (C j - ∑ i, g (.inr (.inr (.inl i))) (.inr (.inr (.inr j)))) ≤ 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hcolle j))).mp
    (le_antisymm hle (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hcolle j)))
  intro j
  have := this j (Finset.mem_univ _)
  dsimp only
  omega

end Transport

section Round

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Rounding a real matrix whose row and column sums are integers, keeping these sums. -/
theorem round_integral_margins (A : α → β → ℝ) (R : α → ℤ) (C : β → ℤ)
    (hR : ∀ i, ∑ j, A i j = R i) (hC : ∀ j, ∑ i, A i j = C j) :
    ∃ B : α → β → ℤ, (∀ i j, B i j = ⌊A i j⌋ ∨ B i j = ⌈A i j⌉) ∧
      (∀ i, ∑ j, B i j = R i) ∧ ∀ j, ∑ i, B i j = C j := by
  obtain ⟨e, he, heR, heC⟩ := transport_integral (fun i j => A i j - ⌊A i j⌋)
    (fun i j => ⌈A i j⌉ - ⌊A i j⌋)
    (fun i j => by
      refine ⟨sub_nonneg.mpr (Int.floor_le _), ?_⟩
      push_cast
      linarith [Int.le_ceil (A i j)])
    (fun i => R i - ∑ j, ⌊A i j⌋) (fun j => C j - ∑ i, ⌊A i j⌋)
    (fun i => by push_cast; rw [Finset.sum_sub_distrib, hR])
    (fun j => by push_cast; rw [Finset.sum_sub_distrib, hC])
  refine ⟨fun i j => ⌊A i j⌋ + e i j, fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · have h1 := he i j
    have h2 := Int.ceil_le_floor_add_one (A i j)
    simp only at h1 ⊢
    omega
  · rw [Finset.sum_add_distrib, heR i]; ring
  · rw [Finset.sum_add_distrib, heC j]; ring

lemma floor_ceil_sub_self (x : ℝ) : ⌊(⌈x⌉ : ℝ) - x⌋ = 0 := by
  rw [sub_eq_add_neg, Int.floor_intCast_add, Int.floor_neg]; ring

lemma ceil_ceil_sub_self (x : ℝ) : ⌈(⌈x⌉ : ℝ) - x⌉ = ⌈x⌉ - ⌊x⌋ := by
  rw [sub_eq_add_neg, Int.ceil_intCast_add, Int.ceil_neg]; ring

lemma floor_sub_floor_self (x : ℝ) : ⌊x - ⌊x⌋⌋ = 0 := by
  rw [Int.floor_sub_intCast]; ring

lemma ceil_sub_floor_self (x : ℝ) : ⌈x - ⌊x⌋⌉ = ⌈x⌉ - ⌊x⌋ := by
  rw [Int.ceil_sub_intCast]

/-- **Baranyai's rounding lemma** for matrices indexed by arbitrary finite types. -/
theorem rounding_fintype (A : α → β → ℝ) :
    ∃ B : α → β → ℤ,
      (∀ i j, B i j = ⌊A i j⌋ ∨ B i j = ⌈A i j⌉) ∧
      (∀ i, ∑ j, B i j = ⌊∑ j, A i j⌋ ∨ ∑ j, B i j = ⌈∑ j, A i j⌉) ∧
      (∀ j, ∑ i, B i j = ⌊∑ i, A i j⌋ ∨ ∑ i, B i j = ⌈∑ i, A i j⌉) ∧
      (∑ i, ∑ j, B i j = ⌊∑ i, ∑ j, A i j⌋ ∨ ∑ i, ∑ j, B i j = ⌈∑ i, ∑ j, A i j⌉) := by
  set r : α → ℝ := fun i => ∑ j, A i j with hr
  set c : β → ℝ := fun j => ∑ i, A i j with hc
  set T : ℝ := ∑ i, ∑ j, A i j with hT
  have hTc : ∑ j, c j = T := by rw [hT, hc, Finset.sum_comm]
  have hTr : ∑ i, r i = T := rfl
  let A' : Option α → Option β → ℝ
    | some i, some j => A i j
    | some i, none => ⌈r i⌉ - r i
    | none, some j => ⌈c j⌉ - c j
    | none, none => T - ⌊T⌋
  let R' : Option α → ℤ
    | some i => ⌈r i⌉
    | none => ∑ j, ⌈c j⌉ - ⌊T⌋
  let C' : Option β → ℤ
    | some j => ⌈c j⌉
    | none => ∑ i, ⌈r i⌉ - ⌊T⌋
  obtain ⟨B', hB, hBR, hBC⟩ := round_integral_margins A' R' C'
    (by
      intro o
      rcases o with _ | i
      · simp only [Fintype.sum_option, A', R']
        push_cast
        rw [Finset.sum_sub_distrib, hTc]; ring
      · simp only [Fintype.sum_option, A', R']
        linarith [show r i = ∑ j, A i j from rfl])
    (by
      intro o
      rcases o with _ | j
      · simp only [Fintype.sum_option, A', C']
        push_cast
        rw [Finset.sum_sub_distrib, hTr]; ring
      · simp only [Fintype.sum_option, A', C']
        linarith [show c j = ∑ i, A i j from rfl])
  refine ⟨fun i j => B' (some i) (some j), fun i j => hB (some i) (some j), ?_, ?_, ?_⟩
  · intro i
    have h1 := hBR (some i)
    simp only [Fintype.sum_option, R'] at h1
    have h2 := hB (some i) none
    simp only [A', floor_ceil_sub_self, ceil_ceil_sub_self] at h2
    change ∑ j, B' (some i) (some j) = ⌊r i⌋ ∨ ∑ j, B' (some i) (some j) = ⌈r i⌉
    omega
  · intro j
    have h1 := hBC (some j)
    simp only [Fintype.sum_option, C'] at h1
    have h2 := hB none (some j)
    simp only [A', floor_ceil_sub_self, ceil_ceil_sub_self] at h2
    change ∑ i, B' (some i) (some j) = ⌊c j⌋ ∨ ∑ i, B' (some i) (some j) = ⌈c j⌉
    omega
  · have hrow : ∀ i, ∑ j, B' (some i) (some j) = ⌈r i⌉ - B' (some i) none := by
      intro i
      have h1 := hBR (some i)
      simp only [Fintype.sum_option, R'] at h1
      omega
    have h1 := hBC none
    simp only [Fintype.sum_option, C'] at h1
    have h2 := hB none none
    simp only [A', floor_sub_floor_self, ceil_sub_floor_self] at h2
    have h3 : ∑ i, ∑ j, B' (some i) (some j) = ∑ i, ⌈r i⌉ - ∑ i, B' (some i) none := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hrow i
    change ∑ i, ∑ j, B' (some i) (some j) = ⌊T⌋ ∨ ∑ i, ∑ j, B' (some i) (some j) = ⌈T⌉
    omega

end Round

end Baranyai
