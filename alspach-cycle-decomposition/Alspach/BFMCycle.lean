module

public import Alspach.Circulant

@[expose] public section

/-!
# BFM, part 1: a connected 2-regular edge set is one cycle list

`exists_cycleList`: if every vertex of a finite type lies on exactly two edges of `F` (no loops)
and the graph of `F` is connected, then some `l` with `IsCycleList l`, `l.length = card V`
lists `F` as `cycleEdges l`. Built on Mathlib's
`IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`.

`pick2`: exactly two of four flags hold, the four candidates are distinct: two neighbours.
-/

namespace Alspach

open SimpleGraph

theorem getElem_idx_eq {V : Type*} {l : List V} {i j : ℕ} (h : i = j) (hi : i < l.length) :
    l[i] = l[j]'(h ▸ hi) := by
  subst h; rfl

/-- Exactly two of four flags hold and the four candidates are distinct: two neighbours. -/
theorem pick2 {V : Type*} (a1 a2 a3 a4 : V) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4) (b1 b2 b3 b4 b : Bool)
    (hc : [b1, b2, b3, b4].count true = 2) :
    ∃ u w : V, u ≠ w ∧ ∀ x, ((x = a1 ∧ b1 = b) ∨ (x = a2 ∧ b2 = b) ∨ (x = a3 ∧ b3 = b) ∨
      (x = a4 ∧ b4 = b)) ↔ (x = u ∨ x = w) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b <;>
    first
    | (exfalso; revert hc; decide)
    | (refine ⟨a1, a2, h12, fun x => ?_⟩; simp; done)
    | (refine ⟨a1, a3, h13, fun x => ?_⟩; simp; done)
    | (refine ⟨a1, a4, h14, fun x => ?_⟩; simp; done)
    | (refine ⟨a2, a3, h23, fun x => ?_⟩; simp; done)
    | (refine ⟨a2, a4, h24, fun x => ?_⟩; simp; done)
    | (refine ⟨a3, a4, h34, fun x => ?_⟩; simp; done)

theorem getElem_dropLast_support {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (i : ℕ) (hi : i < p.support.dropLast.length) : p.support.dropLast[i] = p.getVert i := by
  rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A connected edge set in which every vertex has exactly two neighbours is one cycle through
all vertices, given as a vertex list. -/
theorem exists_cycleList (F : Finset (Sym2 V))
    (hdeg : ∀ v : V, ∃ u w : V, u ≠ w ∧ ∀ x, s(v, x) ∈ F ↔ (x = u ∨ x = w))
    (hloop : ∀ e ∈ F, ¬ e.IsDiag) (v0 : V)
    (hconn : ∀ v, (fromEdgeSet (F : Set (Sym2 V))).Reachable v0 v) :
    ∃ l : List V, IsCycleList l ∧ l.length = Fintype.card V ∧
      ∀ e, e ∈ cycleEdges l ↔ e ∈ F := by
  classical
  set G : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V)) with hG
  have hadj : ∀ v x, G.Adj v x ↔ s(v, x) ∈ F := by
    intro v x
    rw [hG, fromEdgeSet_adj, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rintro rfl
      exact hloop _ h (Sym2.mk_isDiag_iff.2 rfl)
  have hcyc : G.IsCycles := by
    intro v _
    obtain ⟨u, w, huw, h⟩ := hdeg v
    have : G.neighborSet v = {u, w} := by
      ext x
      rw [mem_neighborSet, hadj, h]
      simp
    rw [this, Set.ncard_pair huw]
  obtain ⟨u0, w0, _, h0⟩ := hdeg v0
  have hn : (G.neighborSet v0).Nonempty :=
    ⟨u0, by rw [mem_neighborSet, hadj, h0]; exact Or.inl rfl⟩
  obtain ⟨p, hp, hverts⟩ :=
    hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := G.connectedComponentMk v0) ((ConnectedComponent.mem_supp_iff _ _).2 rfl) hn
  have hsupp : ∀ v, v ∈ p.support := by
    intro v
    rw [← Walk.mem_verts_toSubgraph, hverts, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq]
    exact (hconn v).symm
  have h3 := hp.three_le_length
  obtain ⟨L, hL⟩ : ∃ L, L = p.support.dropLast := ⟨_, rfl⟩
  have hlen : L.length = p.length := by
    rw [hL, List.length_dropLast, Walk.length_support]; simp
  have hget : ∀ i (hi : i < L.length), L[i] = p.getVert i := by
    intro i hi
    subst hL
    exact getElem_dropLast_support p i hi
  have key : ∀ i (hi : i < L.length) (h' : (i + 1) % L.length < L.length),
      L[(i + 1) % L.length]'h' = p.getVert (i + 1) := by
    intro i hi h'
    rcases Nat.lt_or_ge (i + 1) L.length with h | h
    · rw [getElem_idx_eq (Nat.mod_eq_of_lt h) h', hget]
    · have e : (i + 1) % L.length = 0 := by
        rw [show i + 1 = L.length by omega, Nat.mod_self]
      rw [getElem_idx_eq e h', hget, Walk.getVert_zero, show i + 1 = p.length by omega,
        Walk.getVert_length]
  have hmem : ∀ e, e ∈ cycleEdges L ↔
      ∃ i, i < p.length ∧ e = s(p.getVert i, p.getVert (i + 1)) := by
    intro e
    rw [mem_cycleEdges]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, by rw [hget i hi, key i hi]⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < L.length := by omega
      exact ⟨i, hi', by rw [hget i hi', key i hi']⟩
  have hnd : L.Nodup := by rw [hL]; exact hp.nodup_dropLast_support
  have hall : ∀ v, v ∈ L := by
    intro v
    have h1 := hsupp v
    rw [← Walk.dropLast_support_concat, ← hL, List.mem_append, List.mem_singleton] at h1
    rcases h1 with h1 | rfl
    · exact h1
    · have h0 : 0 < L.length := by omega
      have := List.getElem_mem h0
      rw [hget 0 h0, Walk.getVert_zero] at this
      exact this
  have hcard : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd,
      show L.toFinset = Finset.univ from
        Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hall v)),
      Finset.card_univ]
  refine ⟨L, ⟨hnd, by omega⟩, hcard, fun e => ?_⟩
  rw [hmem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (hadj _ _).1 (p.adj_getVert_succ hi)
  · intro he
    induction e using Sym2.ind with
    | h v x =>
      have hvx : G.Adj v x := (hadj v x).2 he
      have hv : v ∈ p.toSubgraph.verts := (Walk.mem_verts_toSubgraph p).2 (hsupp v)
      have hsub := (hp.adj_toSubgraph_iff_of_isCycles hcyc hv x).2 hvx
      obtain ⟨i, hi1, hi2⟩ := (Walk.toSubgraph_adj_iff p).1 hsub
      exact ⟨i, hi2, hi1.symm⟩

end Alspach
