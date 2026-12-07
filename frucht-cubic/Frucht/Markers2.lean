module

public import Frucht.Markers
public import Frucht.Frucht12

@[expose] public section

namespace Frucht

theorem lift_old_walk {G : SimpleGraph (Fin 12)} {H : SimpleGraph MarkerVertex}
    (step : ∀ ⦃x y⦄, G.Adj x y → H.Reachable (some x) (some y))
    {u v : Fin 12} (h : G.Reachable u v) : H.Reachable (some u) (some v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ⟨.nil⟩
  | cons h _ ih => exact (step h).trans ih

theorem marker_root_edge_bypass (k : MarkerKind) (v : Fin 12)
    (h : (marker k).Adj markerRoot (some v)) :
    ((marker k).deleteEdges {s(markerRoot, some v)}).Reachable markerRoot (some v) := by
  obtain ⟨w, he⟩ : ∃ w, s(v, w) = markerEdge k := by
    rcases (marker_adj_root k v).mp h with rfl | rfl
    · exact ⟨k.otherEnd, rfl⟩
    · exact ⟨0, Sym2.eq_swap⟩
  obtain ⟨hv, hw, hne⟩ := (marker_edge_iff k v w).mp he
  have hadj : witness12.Adj v w := (marker_smooth_adj k v w).mpr (.inr ⟨hv, hw, hne⟩)
  have first : ((marker k).deleteEdges {s(markerRoot, some v)}).Adj markerRoot (some w) := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hw, ?_⟩
    simp [markerRoot, hne.symm]
  refine first.reachable.trans (lift_old_walk (G := witness12.deleteEdges {s(v, w)}) ?_ ?_)
  · intro x y hxy
    have ⟨hxy, hxy'⟩ := SimpleGraph.deleteEdges_adj.mp hxy
    refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨?_, ?_⟩)
    · exact (marker_adj_old k x y).mpr ⟨hxy, by simpa [← he] using hxy'⟩
    · simp [markerRoot]
  · rw [Sym2.eq_swap]
    exact witness12_edge_bypass w v hadj.symm

/-- M2: Every marker edge has a bypass inside the marker after deleting that edge. -/
theorem marker_edge_bypass (k : MarkerKind) (u v : MarkerVertex) (h : (marker k).Adj u v) :
    ((marker k).deleteEdges {s(u, v)}).Reachable u v := by
  cases u with
  | none =>
    cases v with
    | none => exact False.elim h
    | some v => exact marker_root_edge_bypass k v h
  | some u =>
    cases v with
    | none =>
      rw [Sym2.eq_swap]
      exact (marker_root_edge_bypass k u h.symm).symm
    | some v =>
      refine lift_old_walk (G := witness12.deleteEdges {s(u, v)}) ?_
        (witness12_edge_bypass u v ((marker_adj_old k u v).mp h).1)
      intro x y hxy
      have ⟨hxy, hxy'⟩ := SimpleGraph.deleteEdges_adj.mp hxy
      by_cases he : s(x, y) = markerEdge k
      · obtain ⟨hx, hy, _⟩ := (marker_edge_iff k x y).mp he
        have hx' : ((marker k).deleteEdges {s(some u, some v)}).Adj (some x) markerRoot :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hx, by simp [markerRoot]⟩
        have hy' : ((marker k).deleteEdges {s(some u, some v)}).Adj markerRoot (some y) :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hy, by simp [markerRoot]⟩
        exact hx'.reachable.trans hy'.reachable
      · refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr
          ⟨(marker_adj_old k x y).mpr ⟨hxy, he⟩, ?_⟩)
        simpa only [Set.mem_singleton_iff, Sym2.eq_iff, Option.some.injEq] using hxy'

/-- M4: A marker automorphism is the identity after smoothing, and hence before smoothing. -/
theorem marker_aut_eq_one (k : MarkerKind) (e : marker k ≃g marker k) : e = 1 := by
  apply RelIso.ext
  intro v
  cases v with
  | none => exact marker_iso_root e
  | some v =>
    have hs := marker_smooth_iso_apply e v
    rw [witness12_aut_eq_one (markerSmoothIso e)] at hs
    exact hs.symm

/-- M4: An isomorphism of markers is possible only within the same kind. -/
theorem marker_iso_kind {k l : MarkerKind} (e : marker k ≃g marker l) : k = l := by
  have he := (marker_smooth_iso_edge e 0 k.otherEnd).mpr rfl
  rw [witness12_aut_eq_one (markerSmoothIso e)] at he
  change markerEdge k = markerEdge l at he
  cases k <;> cases l
  · rfl
  · exact False.elim ((by decide : markerEdge .a ≠ markerEdge .b) he)
  · exact False.elim ((by decide : markerEdge .b ≠ markerEdge .a) he)
  · rfl

/-- M4: Copies of the same kind have exactly one isomorphism respecting their roots. -/
theorem marker_copy_iso_existsUnique {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : MarkerKind} (f : G ≃g marker k) (g : H ≃g marker k) :
    ∃! e : G ≃g H, e (f.symm markerRoot) = g.symm markerRoot := by
  refine ⟨f.trans g.symm, by simp, ?_⟩
  intro e _
  apply RelIso.ext
  intro v
  apply g.injective
  have h := congrArg (fun a : marker k ≃g marker k => a (f v))
    (marker_aut_eq_one k ((f.symm.trans e).trans g))
  simpa using h

#print axioms marker_edge_bypass
#print axioms marker_aut_eq_one
#print axioms marker_iso_kind
#print axioms marker_copy_iso_existsUnique

end Frucht
