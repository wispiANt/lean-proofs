module

-- Modified for this edition. Kept the edge list and rainbow walk sections.

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Nat.Cast.Order.Ring

@[expose] public section

namespace SimpleGraph

/-! ### Typed Walk Edge Lists -/

namespace Walk

section EdgeList

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The list of edges of a walk `p : G.Walk u v`, typed in `G.edgeSet` so that an edge labeling
`c : G.EdgeLabeling α` can be mapped directly over `p.edgeList`. -/
def edgeList {u v : V} (p : G.Walk u v) : List G.edgeSet :=
  p.darts.map fun d ↦ ⟨d.edge, d.edge_mem⟩

/-- Definitional expansion of `SimpleGraph.Walk.edgeList`. -/
lemma edgeList_def {u v : V} (p : G.Walk u v) :
    p.edgeList = p.darts.map fun d ↦ ⟨d.edge, d.edge_mem⟩ := rfl

@[simp, grind =]
theorem edgeList_nil {u : V} : (Walk.nil : G.Walk u u).edgeList = [] := rfl

@[simp, grind =]
theorem edgeList_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.cons h p).edgeList = ⟨s(u, v), h⟩ :: p.edgeList := rfl

@[simp]
theorem edgeList_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).edgeList = p.edgeList := by
  subst_vars
  rfl

@[grind =]
theorem edgeList_map_val {u v : V} (p : G.Walk u v) : p.edgeList.map Subtype.val = p.edges := by
  simp [edgeList, edges]

@[simp, grind =]
theorem length_edgeList {u v : V} (p : G.Walk u v) : p.edgeList.length = p.length := by
  simp [edgeList]

@[simp]
theorem edgeList_eq_nil {u v : V} {p : G.Walk u v} : p.edgeList = [] ↔ p.Nil := by
  simp [edgeList]

@[simp]
theorem edgeList_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).edgeList = p.edgeList ++ q.edgeList := by
  simp [edgeList]

@[simp]
theorem edgeList_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).edgeList = p.edgeList.concat ⟨s(v, w), h⟩ := by
  simp [edgeList]

@[simp]
theorem edgeList_reverse {u v : V} (p : G.Walk u v) : p.reverse.edgeList = p.edgeList.reverse := by
  simp only [edgeList, darts_reverse, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun d _ ↦ Subtype.ext ?_
  simp

theorem mem_edgeList_iff {u v : V} {p : G.Walk u v} {e : G.edgeSet} :
    e ∈ p.edgeList ↔ (e : Sym2 V) ∈ p.edges := by
  rw [← edgeList_map_val]
  exact ⟨fun h ↦ List.mem_map_of_mem h, fun h ↦ by
    obtain ⟨e', he', heq⟩ := List.mem_map.mp h
    exact Subtype.ext heq ▸ he'⟩

@[simp]
theorem edgeList_map (f : G →g G') {u v : V} (p : G.Walk u v) :
    (p.map f).edgeList = p.edgeList.map f.mapEdgeSet := by
  simp only [edgeList, darts_map, List.map_map]
  refine List.map_congr_left fun d _ ↦ Subtype.ext ?_
  rfl

theorem edgeList_mapLe {H : SimpleGraph V} (h : G ≤ H) {u v : V} (p : G.Walk u v) :
    (p.mapLe h).edgeList = p.edgeList.map (Hom.ofLE h).mapEdgeSet :=
  edgeList_map (Hom.ofLE h) p

theorem edgeList_takeUntil_prefix [DecidableEq V] {u v w : V} (p : G.Walk v w)
    (h : u ∈ p.support) : (p.takeUntil u h).edgeList <+: p.edgeList :=
  (p.darts_takeUntil_prefix_darts h).map _

theorem edgeList_dropUntil_suffix [DecidableEq V] {u v w : V} (p : G.Walk v w)
    (h : u ∈ p.support) : (p.dropUntil u h).edgeList <:+ p.edgeList :=
  (p.darts_dropUntil_suffix_darts h).map _

open List in
theorem edgeList_bypass_sublist [DecidableEq V] {u v : V} (p : G.Walk u v) :
    p.bypass.edgeList <+ p.edgeList :=
  p.darts_bypass_sublist_darts.map _

open List in
theorem edgeList_toPath_sublist [DecidableEq V] {u v : V} (p : G.Walk u v) :
    (p.toPath : G.Walk u v).edgeList <+ p.edgeList :=
  p.edgeList_bypass_sublist

end EdgeList

/-! ### Rainbow Walks -/

section IsRainbow

variable {V V' α β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A walk `p : G.Walk u v` is *rainbow* under an edge labeling `c : G.EdgeLabeling α` if the
colors assigned to the edges along `p` are pairwise distinct. -/
def IsRainbow {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) : Prop :=
  (p.edgeList.map (c ·)).Nodup

/-- Definitional expansion of `SimpleGraph.Walk.IsRainbow`. -/
lemma isRainbow_def {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.IsRainbow c = (p.edgeList.map (c ·)).Nodup := rfl

@[grind =]
theorem isRainbow_iff {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α} :
    p.IsRainbow c ↔ (p.edgeList.map (c ·)).Nodup := Iff.rfl

@[simp]
theorem isRainbow_nil {u : V} (c : G.EdgeLabeling α) :
    (Walk.nil : G.Walk u u).IsRainbow c := by
  simp [isRainbow_iff]

@[simp]
theorem isRainbow_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) (c : G.EdgeLabeling α) :
    (Walk.cons h p).IsRainbow c ↔ c ⟨s(u, v), h⟩ ∉ p.edgeList.map (c ·) ∧ p.IsRainbow c := by
  simp [isRainbow_iff]

@[simp]
theorem isRainbow_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v')
    (c : G.EdgeLabeling α) : (p.copy hu hv).IsRainbow c ↔ p.IsRainbow c := by
  subst_vars
  rfl

theorem isRainbow_toWalk {u v : V} (h : G.Adj u v) (c : G.EdgeLabeling α) :
    h.toWalk.IsRainbow c := by
  simp [Adj.toWalk, isRainbow_iff]

theorem isRainbow_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) (c : G.EdgeLabeling α) :
    (p.append q).IsRainbow c ↔
      p.IsRainbow c ∧ q.IsRainbow c ∧ (p.edgeList.map (c ·)).Disjoint (q.edgeList.map (c ·)) := by
  simp [isRainbow_iff, List.nodup_append']

theorem IsRainbow.of_append_left {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    {c : G.EdgeLabeling α} (h : (p.append q).IsRainbow c) : p.IsRainbow c :=
  ((isRainbow_append p q c).mp h).1

theorem IsRainbow.of_append_right {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    {c : G.EdgeLabeling α} (h : (p.append q).IsRainbow c) : q.IsRainbow c :=
  ((isRainbow_append p q c).mp h).2.1

theorem IsRainbow.reverse {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) : p.reverse.IsRainbow c := by
  rw [isRainbow_iff, edgeList_reverse, List.map_reverse, List.nodup_reverse]
  exact h

@[simp]
theorem isRainbow_reverse_iff {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α) :
    p.reverse.IsRainbow c ↔ p.IsRainbow c :=
  ⟨fun h ↦ by simpa using h.reverse, IsRainbow.reverse⟩

/-- Every rainbow walk is a trail (it cannot repeat any edge). -/
theorem IsRainbow.isTrail {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) : p.IsTrail := by
  rw [isTrail_def, ← edgeList_map_val, List.nodup_map_iff Subtype.val_injective]
  exact h.of_map

/-- Taking an initial segment up to a vertex preserves rainbow walks. -/
theorem IsRainbow.takeUntil [DecidableEq V] {u v w : V} {p : G.Walk v w} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) (hu : u ∈ p.support) : (p.takeUntil u hu).IsRainbow c :=
  h.sublist ((p.edgeList_takeUntil_prefix hu).sublist.map (c ·))

/-- Taking a terminal segment from a vertex preserves rainbow walks. -/
theorem IsRainbow.dropUntil [DecidableEq V] {u v w : V} {p : G.Walk v w} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) (hu : u ∈ p.support) : (p.dropUntil u hu).IsRainbow c :=
  h.sublist ((p.edgeList_dropUntil_suffix hu).sublist.map (c ·))

/-- Bypassing repeated vertices in a rainbow walk yields a rainbow path. -/
theorem IsRainbow.bypass [DecidableEq V] {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) : p.bypass.IsRainbow c :=
  h.sublist (p.edgeList_bypass_sublist.map (c ·))

/-- Converting a rainbow walk to a path via `Walk.toPath` preserves rainbow-ness. -/
theorem IsRainbow.toPath [DecidableEq V] {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) : (p.toPath : G.Walk u v).IsRainbow c :=
  h.bypass

/-- Post-composing an edge labeling with an injective color map preserves and reflects rainbow
walks. -/
@[simp]
theorem isRainbow_compRight_iff_of_injective {u v : V} (p : G.Walk u v) (c : G.EdgeLabeling α)
    {f : α → β} (hf : Function.Injective f) :
    p.IsRainbow (c.compRight f) ↔ p.IsRainbow c := by
  have hmap : p.edgeList.map (c.compRight f ·) = (p.edgeList.map (c ·)).map f := by
    rw [List.map_map]
    rfl
  rw [isRainbow_iff, isRainbow_iff, hmap, List.nodup_map_iff hf]

/-- Post-composing an edge labeling with an injective color map preserves rainbow walks. -/
theorem IsRainbow.compRight_of_injective {u v : V} {p : G.Walk u v} {c : G.EdgeLabeling α}
    (h : p.IsRainbow c) {f : α → β} (hf : Function.Injective f) :
    p.IsRainbow (c.compRight f) :=
  (isRainbow_compRight_iff_of_injective p c hf).mpr h

/-- A mapped walk `p.map f` is rainbow under `c` if and only if `p` is rainbow under the pullback
labeling `c.pullback f`. -/
@[simp]
theorem isRainbow_map_iff (f : G →g G') {u v : V} (p : G.Walk u v) (c : G'.EdgeLabeling α) :
    (p.map f).IsRainbow c ↔ p.IsRainbow (c.pullback f) := by
  have hmap : (p.map f).edgeList.map (c ·) = p.edgeList.map (c.pullback f ·) := by
    rw [edgeList_map, List.map_map]
    rfl
  rw [isRainbow_iff, isRainbow_iff, hmap]

/-- Mapping a rainbow walk along a graph homomorphism preserves rainbow-ness relative to the
pulled-back coloring. -/
theorem IsRainbow.map {f : G →g G'} {u v : V} {p : G.Walk u v} {c : G'.EdgeLabeling α}
    (h : p.IsRainbow (c.pullback f)) : (p.map f).IsRainbow c :=
  (isRainbow_map_iff f p c).mpr h

/-- A walk mapped into a supergraph `G ≤ H` is rainbow under `c` iff it is rainbow under
`c.pullback (.ofLE h)`. -/
theorem isRainbow_mapLe_iff {H : SimpleGraph V} (h : G ≤ H) {u v : V} (p : G.Walk u v)
    (c : H.EdgeLabeling α) : (p.mapLe h).IsRainbow c ↔ p.IsRainbow (c.pullback (.ofLE h)) :=
  isRainbow_map_iff (.ofLE h) p c

/-- Pushing a walk into a supergraph `G ≤ H` preserves rainbow-ness under
`c.pullback (.ofLE h)`. -/
theorem IsRainbow.mapLe {H : SimpleGraph V} (h : G ≤ H) {u v : V} {p : G.Walk u v}
    {c : H.EdgeLabeling α} (hp : p.IsRainbow (c.pullback (.ofLE h))) : (p.mapLe h).IsRainbow c :=
  hp.map

/-- Every walk of a graph with injective edge labeling that is a trail is rainbow. -/
theorem IsTrail.isRainbow_of_injective {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    {c : G.EdgeLabeling α} (hc : Function.Injective (c ·)) : p.IsRainbow c := by
  rw [isRainbow_iff, List.nodup_map_iff hc, ← List.nodup_map_iff Subtype.val_injective,
    edgeList_map_val]
  exact hp.edges_nodup

/-- Under a constant (subsingleton-valued) edge labeling, any rainbow walk has length at most
`1`. -/
theorem IsRainbow.length_le_one_of_subsingleton [Subsingleton α] {u v : V} {p : G.Walk u v}
    {c : G.EdgeLabeling α} (hp : p.IsRainbow c) : p.length ≤ 1 := by
  cases p with
  | nil => simp
  | cons h₁ q =>
    cases q with
    | nil => simp
    | cons h₂ r =>
      exfalso
      have hnd := (isRainbow_cons h₁ (Walk.cons h₂ r) c).mp hp
      have heq : c ⟨s(_, _), h₁⟩ = c ⟨s(_, _), h₂⟩ := Subsingleton.elim _ _
      exact hnd.1 (by simp [heq])

end IsRainbow

end Walk
end SimpleGraph
