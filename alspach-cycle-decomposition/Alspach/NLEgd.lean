module

public import Alspach.EvenGraphDecomp
public import Alspach.ChainComp

@[expose] public section

/-!
# V Lemma 39 in the list world of the Asym chain

`evenGraphDecomp39` decomposes an even `SimpleGraph` into based cycle walks. The Asym chain works
with an edge set `L : Finset (Sym2 V)` and cycles given as vertex lists (`IsCycleList`,
`cycleEdges`). `egd_list` transfers Lemma 39: an even loopless edge set `L` is `cycs A` for
edge-disjoint cycles `A` any two of which share at most two vertices.

The vertex list of a cycle walk `p` is `p.support.dropLast` (`walkList`); its `cycleEdges` are
exactly `p.edges` (`cycleEdges_walkList`).
-/

open SimpleGraph

namespace Alspach

namespace NL

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem walk_dropLast_append {u w : V} (p : G.Walk u w) :
    p.support.dropLast ++ [w] = p.support := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    rw [Walk.support_cons]
    obtain ⟨t, ht⟩ : ∃ t, q.support = b :: t := ⟨_, q.support_eq_cons⟩
    rw [ht] at ih ⊢
    rw [List.dropLast_cons₂, List.cons_append, ih]

theorem walk_edges_eq {u w : V} (p : G.Walk u w) :
    p.edges = (p.support.dropLast.zip p.support.tail).map (fun q => s(q.1, q.2)) := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    obtain ⟨t, ht⟩ : ∃ t, q.support = b :: t := ⟨_, q.support_eq_cons⟩
    rw [Walk.edges_cons, ih, Walk.support_cons, ht]
    simp

/-- The vertex list of a closed walk: its support without the repeated last vertex. -/
def walkList {v : V} (p : G.Walk v v) : List V := p.support.dropLast

theorem walkList_length {v : V} (p : G.Walk v v) : (walkList p).length = p.length := by
  simp [walkList, List.length_dropLast, Walk.length_support]

theorem walkList_spec {v : V} (p : G.Walk v v) (hp : 1 ≤ p.length) :
    ∃ d, walkList p = v :: d ∧ p.support.tail = d ++ [v] := by
  have h1 := walk_dropLast_append p
  have hlen := walkList_length p
  rcases hw : walkList p with _ | ⟨d0, d⟩
  · rw [hw] at hlen
    simp at hlen
    omega
  · have hw' : p.support.dropLast = d0 :: d := hw
    have h3 : d0 :: (d ++ [v]) = v :: p.support.tail := by
      rw [← List.cons_append, ← hw', h1]
      exact p.support_eq_cons
    obtain ⟨rfl, h4⟩ := List.cons.inj h3
    exact ⟨d, rfl, h4.symm⟩

theorem walkList_rotate {v : V} (p : G.Walk v v) (hp : 1 ≤ p.length) :
    (walkList p).rotate 1 = p.support.tail := by
  obtain ⟨d, hd, ht⟩ := walkList_spec p hp
  rw [hd, ht, List.rotate_cons_succ, List.rotate_zero]

theorem cycleEdges_walkList {v : V} (p : G.Walk v v) (hp : 1 ≤ p.length) :
    cycleEdges (walkList p) = p.edges := by
  rw [cycleEdges, walkList_rotate p hp, walk_edges_eq p]
  rfl

theorem mem_walkList {v : V} (p : G.Walk v v) (hp : 1 ≤ p.length) (x : V) :
    x ∈ walkList p ↔ x ∈ p.support := by
  obtain ⟨d, hd, -⟩ := walkList_spec p hp
  rw [← walk_dropLast_append p]
  change x ∈ walkList p ↔ x ∈ walkList p ++ [v]
  rw [List.mem_append, hd]
  simp only [List.mem_cons, List.mem_singleton]
  tauto

theorem isCycleList_walkList {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    IsCycleList (walkList p) := by
  have h3 := hp.three_le_length
  refine ⟨?_, by rw [walkList_length]; exact h3⟩
  rw [← List.nodup_rotate (n := 1), walkList_rotate p (by omega)]
  exact hp.support_nodup

/-- The vertex list of a decomposition cycle. -/
def dcList (c : DecompCycle G) : List V := walkList c.2.1

theorem dcList_isCycle (c : DecompCycle G) : IsCycleList (dcList c) :=
  isCycleList_walkList c.2.2

theorem dcList_edges (c : DecompCycle G) : cycleEdges (dcList c) = c.edges :=
  cycleEdges_walkList c.2.1 (by have := c.2.2.three_le_length; omega)

theorem dcList_verts (c : DecompCycle G) : (dcList c).toFinset = c.verts := by
  ext x
  rw [List.mem_toFinset, DecompCycle.verts, List.mem_toFinset]
  exact mem_walkList c.2.1 (by have := c.2.2.three_le_length; omega) x

/-- **V Lemma 39, list form.** An even loopless edge set `L` is the edge set of edge-disjoint
cycles `A` (`edgesOf A` has no repeats, `cycs A = L`), any two of which share at most two
vertices. -/
theorem egd_list [Fintype V] {L : Finset (Sym2 V)} (hL : NoLoop L) (hev : ∀ v, Even (deg L v)) :
    ∃ A : List (List V), (∀ c ∈ A, IsCycleList c) ∧ (edgesOf A).Nodup ∧ cycs A = L ∧
      A.Pairwise (fun c d => (c.toFinset ∩ d.toFinset).card ≤ 2) := by
  classical
  let G : SimpleGraph V := SimpleGraph.fromEdgeSet (L : Set (Sym2 V))
  letI : Fintype G.edgeSet := G.fintypeEdgeSet
  have hmem : ∀ e, e ∈ G.edgeSet ↔ e ∈ L := by
    intro e
    simp only [G, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, hL e h⟩⟩
  have hdeg : ∀ x, Even (G.degree x) := by
    intro x
    rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
    have : (G.edgeFinset.filter (fun e => x ∈ e)) = L.filter (fun e => x ∈ e) := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, hmem]
    convert hev x using 2
    unfold deg
    rw [← this]
  obtain ⟨cs, hperm, hpair⟩ := evenGraphDecomp39 (G := G) hdeg
  refine ⟨cs.map dcList, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hc
    exact dcList_isCycle d
  · have h : edgesOf (cs.map dcList) = cs.flatMap DecompCycle.edges := by
      unfold edgesOf
      rw [List.flatMap_map]
      congr 1
      funext c
      exact dcList_edges c
    rw [h]
    exact hperm.nodup_iff.2 (Finset.nodup_toList _)
  · ext e
    rw [mem_cycs]
    constructor
    · rintro ⟨c, hc, he⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      rw [dcList_edges] at he
      have : e ∈ cs.flatMap DecompCycle.edges := List.mem_flatMap.2 ⟨d, hd, he⟩
      have h2 := hperm.subset this
      exact (hmem e).1 (SimpleGraph.mem_edgeFinset.1 (Finset.mem_toList.1 h2))
    · intro he
      have h2 : e ∈ cs.flatMap DecompCycle.edges := hperm.symm.subset
        (Finset.mem_toList.2 (SimpleGraph.mem_edgeFinset.2 ((hmem e).2 he)))
      obtain ⟨d, hd, hde⟩ := List.mem_flatMap.1 h2
      exact ⟨dcList d, List.mem_map.2 ⟨d, hd, rfl⟩, by rw [dcList_edges]; exact hde⟩
  · refine List.pairwise_map.2 (hpair.imp fun {a b} h => ?_)
    rw [dcList_verts, dcList_verts]
    exact h

end NL

end Alspach
