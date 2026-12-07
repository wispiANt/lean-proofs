module

public import Frucht.Witness

@[expose] public section

namespace Frucht

inductive MarkerKind where
  | a
  | b
  deriving DecidableEq

/-- Old vertices retain their witness labels; the new vertex is `none`. -/
abbrev MarkerVertex := Option (Fin 12)

def markerRoot : MarkerVertex := none

def MarkerKind.otherEnd : MarkerKind → Fin 12
  | .a => 1
  | .b => 4

/-- The unoriented witness edge subdivided by a marker. -/
def markerEdge (k : MarkerKind) : Sym2 (Fin 12) := s(0, k.otherEnd)

def markerAdj (k : MarkerKind) : MarkerVertex → MarkerVertex → Prop
  | none, none => False
  | none, some v | some v, none => v = 0 ∨ v = k.otherEnd
  | some u, some v => witness12.Adj u v ∧ s(u, v) ≠ markerEdge k

def marker (k : MarkerKind) : SimpleGraph MarkerVertex where
  Adj := markerAdj k
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨by
    intro u h
    cases u with
    | none => exact h
    | some u => exact witness12.loopless.irrefl u h.1⟩

instance (k : MarkerKind) : DecidableRel (marker k).Adj := fun u v =>
  match u, v with
  | none, none => inferInstanceAs (Decidable False)
  | none, some v | some v, none => inferInstanceAs (Decidable (v = 0 ∨ v = k.otherEnd))
  | some u, some v =>
      inferInstanceAs (Decidable (witness12.Adj u v ∧ s(u, v) ≠ markerEdge k))

@[simp] theorem marker_adj_root (k : MarkerKind) (v : Fin 12) :
    (marker k).Adj markerRoot (some v) ↔ v = 0 ∨ v = k.otherEnd := Iff.rfl

@[simp] theorem marker_adj_old (k : MarkerKind) (u v : Fin 12) :
    (marker k).Adj (some u) (some v) ↔ witness12.Adj u v ∧ s(u, v) ≠ markerEdge k :=
  Iff.rfl

theorem marker_card : Fintype.card MarkerVertex = 13 := by decide

theorem marker_root_degree (k : MarkerKind) : (marker k).degree markerRoot = 2 := by
  cases k <;> decide

theorem marker_old_degree (k : MarkerKind) (v : Fin 12) :
    (marker k).degree (some v) = witness12.degree v := by
  revert v
  cases k <;> decide

theorem marker_degree_two_iff (k : MarkerKind) (v : MarkerVertex) :
    (marker k).degree v = 2 ↔ v = markerRoot := by
  cases v with
  | none =>
    change (marker k).degree markerRoot = 2 ↔ markerRoot = markerRoot
    simp only [marker_root_degree]
  | some v => simp [markerRoot, marker_old_degree, witness12_degree]

/-- The removed edge is exactly the pair of distinct neighbors of the root. -/
theorem marker_edge_iff (k : MarkerKind) (u v : Fin 12) :
    s(u, v) = markerEdge k ↔
      (marker k).Adj (some u) markerRoot ∧ (marker k).Adj markerRoot (some v) ∧ u ≠ v := by
  revert u v
  cases k <;> decide

theorem marker_edge_adj (k : MarkerKind) (u v : Fin 12)
    (h : s(u, v) = markerEdge k) : witness12.Adj u v := by
  revert u v
  cases k <;> decide

theorem marker_lift_step (k : MarkerKind) {u v : Fin 12} (h : witness12.Adj u v) :
    (marker k).Reachable (some u) (some v) := by
  by_cases he : s(u, v) = markerEdge k
  · obtain ⟨hu, hv, _⟩ := (marker_edge_iff k u v).mp he
    exact hu.reachable.trans hv.reachable
  · exact ((marker_adj_old k u v).mpr ⟨h, he⟩).reachable

theorem marker_connected (k : MarkerKind) : (marker k).Connected := by
  have lift (a b : Fin 12) (w : witness12.Walk a b) :
      (marker k).Reachable (some a) (some b) := by
    induction w with
    | nil => exact ⟨.nil⟩
    | cons h _ ih => exact (marker_lift_step k h).trans ih
  refine (SimpleGraph.connected_iff_exists_forall_reachable (marker k)).mpr ⟨markerRoot, ?_⟩
  intro v
  cases v with
  | none => exact ⟨.nil⟩
  | some v =>
    have h0 : (marker k).Adj markerRoot (some 0) := (marker_adj_root k 0).mpr (Or.inl rfl)
    refine h0.reachable.trans ?_
    obtain ⟨w⟩ := witness12_connected 0 v
    exact lift 0 v w

/-- Smoothing the root adds back precisely its two neighbors' edge. -/
theorem marker_smooth_adj (k : MarkerKind) (u v : Fin 12) :
    witness12.Adj u v ↔ (marker k).Adj (some u) (some v) ∨
      ((marker k).Adj (some u) markerRoot ∧ (marker k).Adj markerRoot (some v) ∧ u ≠ v) := by
  rw [marker_adj_old, ← marker_edge_iff]
  by_cases h : s(u, v) = markerEdge k
  · simp [h, marker_edge_adj k u v h]
  · simp [h]

theorem marker_iso_root {k l : MarkerKind} (e : marker k ≃g marker l) :
    e markerRoot = markerRoot := by
  have hdeg : (marker k).degree markerRoot = (marker l).degree (e markerRoot) := by
    simpa only [SimpleGraph.card_neighborSet_eq_degree] using
      Fintype.card_congr (e.mapNeighborSet markerRoot)
  exact (marker_degree_two_iff l _).mp (hdeg.symm.trans (marker_root_degree k))

def markerOldMap {k l : MarkerKind} (e : marker k ≃g marker l) (u : Fin 12) : Fin 12 :=
  (e (some u)).getD 0

theorem markerOldMap_spec {k l : MarkerKind} (e : marker k ≃g marker l) (u : Fin 12) :
    some (markerOldMap e u) = e (some u) := by
  unfold markerOldMap
  cases h : e (some u) with
  | none =>
    have hn : some u = markerRoot := e.injective (h.trans (marker_iso_root e).symm)
    change some u = none at hn
    cases hn
  | some v => rfl

theorem markerOldMap_leftInverse {k l : MarkerKind} (e : marker k ≃g marker l) :
    Function.LeftInverse (markerOldMap e.symm) (markerOldMap e) := by
  intro u
  apply Option.some.inj
  rw [markerOldMap_spec, markerOldMap_spec]
  exact e.symm_apply_apply _

/-- A marker isomorphism restricts to a witness isomorphism after smoothing. -/
def markerSmoothIso {k l : MarkerKind} (e : marker k ≃g marker l) : witness12 ≃g witness12 where
  toEquiv := ⟨markerOldMap e, markerOldMap e.symm, markerOldMap_leftInverse e,
    markerOldMap_leftInverse e.symm⟩
  map_rel_iff' := by
    intro u v
    change witness12.Adj (markerOldMap e u) (markerOldMap e v) ↔ witness12.Adj u v
    have hne : markerOldMap e u ≠ markerOldMap e v ↔ u ≠ v := by
      apply not_congr
      rw [← Option.some.injEq, markerOldMap_spec, markerOldMap_spec, e.injective.eq_iff,
        Option.some.injEq]
    rw [marker_smooth_adj l, marker_smooth_adj k, markerOldMap_spec, markerOldMap_spec, hne]
    conv_lhs => rw [← marker_iso_root e]
    simp only [e.map_rel_iff]

@[simp] theorem marker_smooth_iso_apply {k l : MarkerKind} (e : marker k ≃g marker l)
    (v : Fin 12) : some (markerSmoothIso e v) = e (some v) := markerOldMap_spec e v

/-- The smoothed isomorphism carries the subdivided edge to the subdivided edge. -/
theorem marker_smooth_iso_edge {k l : MarkerKind} (e : marker k ≃g marker l) (u v : Fin 12) :
    s(markerSmoothIso e u, markerSmoothIso e v) = markerEdge l ↔ s(u, v) = markerEdge k := by
  rw [marker_edge_iff l, marker_edge_iff k, marker_smooth_iso_apply, marker_smooth_iso_apply,
    (markerSmoothIso e).injective.ne_iff]
  conv_lhs => rw [← marker_iso_root e]
  simp only [e.map_rel_iff]

#print axioms marker_card
#print axioms marker_root_degree
#print axioms marker_old_degree
#print axioms marker_degree_two_iff
#print axioms marker_connected
#print axioms marker_iso_root
#print axioms markerSmoothIso
#print axioms marker_smooth_iso_edge

end Frucht
