module

public import Alspach.Bridge

@[expose] public section

/-!
# Hamilton cycles from 2-regular connected edge sets (tool)

`exists_hamList`: if every vertex of a finite type has exactly two neighbours in an edge set `E`
(no loops) and `fromEdgeSet E` is connected, then `E` is the edge set of one Hamilton cycle,
given as a vertex list in this API's format (`IsCycleList`, length `card V`, `cycleEdges`).
It rests on Mathlib's `IsCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp`.
-/

namespace Alspach

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `cycleEdges` of the tail of a closed walk's support are the walk's edges. -/
theorem mem_cycleEdges_tail_iff {G : SimpleGraph V} {v : V} (p : G.Walk v v) (hl : 1 ≤ p.length)
    (a b : V) :
    s(a, b) ∈ cycleEdges p.support.tail ↔ p.toSubgraph.Adj a b := by
  rw [Walk.toSubgraph_adj_iff]
  have hlen : p.support.tail.length = p.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hget : ∀ (i : ℕ) (hi : i < p.support.tail.length),
      p.support.tail[i] = p.getVert (i + 1) := by
    intro i hi
    rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
  rw [mem_cycleEdges]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [hget, hget] at he
    by_cases hlast : i + 1 = p.support.tail.length
    · refine ⟨0, ?_, by omega⟩
      have h0 : (i + 1) % p.support.tail.length = 0 := by rw [hlast, Nat.mod_self]
      simp only [h0, zero_add] at he
      rw [hlast, hlen, Walk.getVert_length] at he
      rw [Walk.getVert_zero, zero_add]
      exact he.symm
    · refine ⟨i + 1, ?_, by omega⟩
      have h1 : (i + 1) % p.support.tail.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [h1] at he
      exact he.symm
  · rintro ⟨i, he, hi⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · refine ⟨p.support.tail.length - 1, by omega, ?_⟩
      rw [hget, hget]
      have h0 : (p.support.tail.length - 1 + 1) % p.support.tail.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [h0, zero_add]
      rw [Nat.sub_add_cancel (by omega), hlen, Walk.getVert_length]
      rw [Walk.getVert_zero, zero_add] at he
      exact he.symm
    · refine ⟨i - 1, by omega, ?_⟩
      rw [hget, hget]
      rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt (show i < p.support.tail.length by omega)]
      exact he.symm

/-- A 2-regular connected edge set is one Hamilton cycle. -/
theorem exists_hamList (E : Finset (Sym2 V)) (hloop : ∀ e ∈ E, ¬ e.IsDiag)
    (hreg : ∀ v : V, (univ.filter (fun w => s(v, w) ∈ E)).card = 2)
    (hconn : (fromEdgeSet (E : Set (Sym2 V))).Connected) :
    ∃ l : List V, IsCycleList l ∧ l.length = Fintype.card V ∧
      ∀ e, e ∈ cycleEdges l ↔ e ∈ E := by
  classical
  set G := fromEdgeSet (E : Set (Sym2 V)) with hG
  have hadj : ∀ a b, G.Adj a b ↔ s(a, b) ∈ E := by
    intro a b
    rw [hG, fromEdgeSet_adj]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, fun hab => hloop _ h ?_⟩
      rw [hab]; exact Sym2.mk_isDiag_iff.2 rfl
  have hnb : ∀ v, G.neighborSet v = ((univ.filter (fun w => s(v, w) ∈ E) : Finset V) : Set V) := by
    intro v; ext w; simp [mem_neighborSet, hadj]
  have hcyc : G.IsCycles := by
    intro v _
    rw [hnb, Set.ncard_coe_finset, hreg]
  obtain ⟨v⟩ := hconn.nonempty
  have hne : (G.neighborSet v).Nonempty := by
    rw [hnb]
    have : (univ.filter (fun w => s(v, w) ∈ E)).Nonempty := by
      rw [← Finset.card_pos, hreg]; omega
    obtain ⟨w, hw⟩ := this
    exact ⟨w, Finset.mem_coe.2 hw⟩
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (by rw [ConnectedComponent.mem_supp_iff]) hne
  have hall : ∀ u, u ∈ p.toSubgraph.verts := by
    intro u
    rw [hverts, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hconn.preconnected u v
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hnd : p.support.tail.Nodup := hp.support_nodup
  have hmem : ∀ u, u ∈ p.support.tail := by
    intro u
    have hu : u ∈ p.support := (Walk.mem_verts_toSubgraph p).1 (hall u)
    rw [Walk.support_eq_cons] at hu
    rcases List.mem_cons.1 hu with rfl | h
    · exact Walk.end_mem_tail_support hp.not_nil
    · exact h
  refine ⟨p.support.tail, ⟨hnd, ?_⟩, ?_, ?_⟩
  · rw [List.length_tail, Walk.length_support]; omega
  · rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext u; simp [hmem u]
  · intro e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_cycleEdges_tail_iff p (by omega),
        hp.adj_toSubgraph_iff_of_isCycles hcyc (hall a), hadj]

end Alspach
