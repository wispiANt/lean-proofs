module

public import Frucht.Bridges
public import Frucht.Connect

@[expose] public section

namespace Frucht

open SimpleGraph
open scoped Sym2

universe u

variable {G : Type u} [Group G] {k : ℕ} (s : Fin k → G)

theorem attachment_adj (g : G) (p : ArcPoint k) :
    (buildGraph s).Adj (.spine g p) (.mark g p markerRoot) := ⟨rfl, rfl, rfl⟩

def markerCopyHom (g : G) (p : ArcPoint k) : marker p.kind →g buildGraph s :=
  ⟨BuildVertex.mark g p, fun h => ⟨rfl, rfl, h⟩⟩

noncomputable abbrev cayleyGen (G : Type u) [Group G] [Finite G] :
    Fin (genCount G) → G := fun i => (genEquiv G i).val

/-- C6: every marker reaches the connected core through its attachment. -/
theorem cayleyBuild_connected [Finite G] (h : 3 ≤ Nat.card G) : (cayleyBuild G).Connected := by
  let i : Fin (genCount G) := ⟨0, by have := genCount_two_le G h; omega⟩
  refine (connected_iff_exists_forall_reachable (cayleyBuild G)).mpr ⟨.port 1 (i, false), ?_⟩
  have core {v : BuildVertex G (genCount G)} (hv : v.IsCore) :
      (cayleyBuild G).Reachable (.port 1 (i, false)) v :=
    (cayley_core_reachable (v := .port 1 (i, false)) trivial hv).mono (coreGraph_le (cayleyGen G))
  intro v
  cases v with
  | port => exact core trivial
  | spine => exact core trivial
  | mark g p z =>
    exact (core (v := .spine g p) trivial).trans
      ((attachment_adj (cayleyGen G) g p).reachable.trans
        (((marker_connected p.kind) markerRoot z).map (markerCopyHom (cayleyGen G) g p)))

/-- R7: the actual bridges are precisely the spine-to-root attachments. -/
theorem build_mem_actualBridges_iff [Finite G] (hk : 2 ≤ k) (hs : ∀ i, s i ≠ 1)
    (e : Sym2 (BuildVertex G k)) : e ∈ actualBridges (buildGraph s) ↔
      ∃ g p, e = s(BuildVertex.spine g p, BuildVertex.mark g p markerRoot) := by
  constructor
  · refine Sym2.ind (fun v w => ?_) e
    rintro ⟨ha, hb⟩
    have fromSpine (g : G) (p : ArcPoint k) (x : BuildVertex G k)
        (ha : (buildGraph s).Adj (.spine g p) x)
        (hb : (buildGraph s).IsBridge s(.spine g p, x)) : x = .mark g p markerRoot :=
      Classical.byContradiction fun h => spine_edge_not_isBridge s g p (hs p.1) ha h hb
    cases v with
    | spine g p =>
      rw [fromSpine g p w ha hb]
      exact ⟨g, p, rfl⟩
    | port g p =>
      cases w with
      | port h q => exact (ring_edge_not_bridge s hk ha hb).elim
      | spine h q =>
        have he := fromSpine h q (.port g p) ha.symm (by rwa [Sym2.eq_swap])
        cases he
      | mark => exact False.elim ha
    | mark g p z =>
      cases w with
      | port => exact False.elim ha
      | spine h q =>
        rw [fromSpine h q (.mark g p z) ha.symm (by rwa [Sym2.eq_swap])]
        exact ⟨h, q, Sym2.eq_swap⟩
      | mark => exact (marker_edge_not_bridge s ha hb).elim
  · rintro ⟨g, p, rfl⟩
    exact attachment_mem_actualBridges s g p

/-- The graph left after deleting every actual bridge. -/
def bridgeFree {V : Type*} (H : SimpleGraph V) : SimpleGraph V :=
  H.deleteEdges (actualBridges H)

/-- Isomorphisms restrict to the graphs with bridges removed. -/
def bridgeFreeIso {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W} (f : H ≃g K) :
    bridgeFree H ≃g bridgeFree K where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro x y
    change (bridgeFree K).Adj (f x) (f y) ↔ (bridgeFree H).Adj x y
    simp only [bridgeFree, deleteEdges_adj, f.map_adj_iff]
    rw [← Sym2.map_mk, map_mem_actualBridges_iff f]

/-- One key for all core vertices, and one per marker copy. -/
def BuildVertex.componentKey : BuildVertex G k → Option (G × ArcPoint k)
  | .mark g p _ => some (g, p)
  | _ => none

theorem componentKey_eq_iff (v w : BuildVertex G k) :
    v.componentKey = w.componentKey ↔ (v.IsCore ∧ w.IsCore) ∨
      ∃ g p a b, v = .mark g p a ∧ w = .mark g p b := by
  cases v <;> cases w <;> simp [BuildVertex.componentKey, BuildVertex.IsCore, and_assoc]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

theorem componentKey_eq_of_adj {x y : BuildVertex G k}
    (h : (bridgeFree (buildGraph s)).Adj x y) : x.componentKey = y.componentKey := by
  obtain ⟨ha, hn⟩ := deleteEdges_adj.mp h
  have stay (g : G) (p : ArcPoint k) (z : MarkerVertex) (v : BuildVertex G k)
      (ha : (buildGraph s).Adj (.mark g p z) v)
      (hn : s(BuildVertex.mark g p z, v) ∉ actualBridges (buildGraph s)) :
      v.componentKey = some (g, p) := by
    rcases (mark_neighbors s g p z v).mp ha with ⟨a, _, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hn (Sym2.eq_swap ▸ attachment_mem_actualBridges s g p)).elim
  cases x with
  | mark g p z => exact (stay g p z y ha hn).symm
  | port g p =>
    cases y with
    | mark a q z => exact stay a q z _ ha.symm (Sym2.eq_swap ▸ hn)
    | _ => rfl
  | spine g p =>
    cases y with
    | mark a q z => exact stay a q z _ ha.symm (Sym2.eq_swap ▸ hn)
    | _ => rfl

theorem componentKey_eq_of_walk {x y : BuildVertex G k}
    (w : (bridgeFree (buildGraph s)).Walk x y) : x.componentKey = y.componentKey := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (componentKey_eq_of_adj s h).trans ih

theorem coreGraph_le_bridgeFree [Finite G] (hk : 2 ≤ k) (hs : ∀ i, s i ≠ 1) :
    coreGraph s ≤ bridgeFree (buildGraph s) := by
  intro x y h
  refine deleteEdges_adj.mpr ⟨h.1, ?_⟩
  intro hb
  obtain ⟨g, p, he⟩ := (build_mem_actualBridges_iff s hk hs _).mp hb
  rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact h.2.2
  · exact h.2.1

def markerCopyBridgeFreeHom [Finite G] (hk : 2 ≤ k) (hs : ∀ i, s i ≠ 1)
    (g : G) (p : ArcPoint k) : marker p.kind →g bridgeFree (buildGraph s) where
  toFun := BuildVertex.mark g p
  map_rel' {x y} h := by
    refine deleteEdges_adj.mpr ⟨⟨rfl, rfl, h⟩, ?_⟩
    intro hb
    obtain ⟨a, q, he⟩ := (build_mem_actualBridges_iff s hk hs _).mp hb
    rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨_, he⟩ <;> cases he

theorem cayleyGen_ne_one [Finite G] (i : Fin (genCount G)) : cayleyGen G i ≠ 1 :=
  (genEquiv G i).property

/-- R8: the components after bridge deletion are the core and the individual marker copies. -/
theorem cayley_bridgeFree_reachable_iff [Finite G] (h : 3 ≤ Nat.card G)
    (v w : BuildVertex G (genCount G)) : (bridgeFree (cayleyBuild G)).Reachable v w ↔
      (v.IsCore ∧ w.IsCore) ∨ ∃ g p a b, v = .mark g p a ∧ w = .mark g p b := by
  have hk := genCount_two_le G h
  constructor
  · rintro ⟨walk⟩
    exact (componentKey_eq_iff v w).mp (componentKey_eq_of_walk (cayleyGen G) walk)
  · rintro (⟨hv, hw⟩ | ⟨g, p, a, b, rfl, rfl⟩)
    · exact (cayley_core_reachable hv hw).mono
        (coreGraph_le_bridgeFree (cayleyGen G) hk cayleyGen_ne_one)
    · exact ((marker_connected p.kind) a b).map
        (markerCopyBridgeFreeHom (cayleyGen G) hk cayleyGen_ne_one g p)

/-- An original bridge incident to the bridge-deleted component of `v`. -/
def BridgeIncident {V : Type*} (H : SimpleGraph V) (v : V) (e : Sym2 V) : Prop :=
  e ∈ actualBridges H ∧ ∃ x y, e = s(x, y) ∧ (bridgeFree H).Reachable v x

theorem BridgeIncident.map {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    (f : H ≃g K) {v : V} {e : Sym2 V} (h : BridgeIncident H v e) :
    BridgeIncident K (f v) (e.map f) := by
  obtain ⟨hb, x, y, rfl, hr⟩ := h
  exact ⟨(map_mem_actualBridges_iff f _).mpr hb, f x, f y, Sym2.map_mk _ _ _,
    hr.map (bridgeFreeIso f).toHom⟩

variable [Finite G]

theorem cayley_mem_actualBridges_iff (h : 3 ≤ Nat.card G)
    (e : Sym2 (BuildVertex G (genCount G))) : e ∈ actualBridges (cayleyBuild G) ↔
      ∃ g p, e = s(BuildVertex.spine g p, BuildVertex.mark g p markerRoot) :=
  build_mem_actualBridges_iff (cayleyGen G) (genCount_two_le G h) cayleyGen_ne_one e

/-- R9: a marker component is incident to exactly its own attachment bridge. -/
theorem cayley_marker_bridgeIncident_iff (h : 3 ≤ Nat.card G) (g : G)
    (p : ArcPoint (genCount G)) (z : MarkerVertex) (e : Sym2 (BuildVertex G (genCount G))) :
    BridgeIncident (cayleyBuild G) (.mark g p z) e ↔
      e = s(BuildVertex.spine g p, BuildVertex.mark g p markerRoot) := by
  constructor
  · rintro ⟨hb, x, y, rfl, hr⟩
    obtain ⟨a, q, he⟩ := (cayley_mem_actualBridges_iff h _).mp hb
    rcases (cayley_bridgeFree_reachable_iff h _ _).mp hr with ⟨hc, _⟩ | ⟨b, r, v, w, hv, rfl⟩
    · exact hc.elim
    · obtain ⟨rfl, rfl, _⟩ := BuildVertex.mark.inj hv
      rcases Sym2.eq_iff.mp he with ⟨hx, _⟩ | ⟨hx, _⟩
      · cases hx
      · obtain ⟨rfl, rfl, _⟩ := BuildVertex.mark.inj hx
        exact he
  · rintro rfl
    exact ⟨attachment_mem_actualBridges (cayleyGen G) g p,
      .mark g p markerRoot, .spine g p, Sym2.eq_swap,
      (cayley_bridgeFree_reachable_iff h _ _).mpr (.inr ⟨g, p, z, markerRoot, rfl, rfl⟩)⟩

/-- R9: precisely the core component is incident to two distinct bridges. -/
theorem cayley_isCore_iff_two_incident_bridges (h : 3 ≤ Nat.card G)
    (v : BuildVertex G (genCount G)) : v.IsCore ↔
      ∃ e₁ e₂, e₁ ≠ e₂ ∧ BridgeIncident (cayleyBuild G) v e₁ ∧
        BridgeIncident (cayleyBuild G) v e₂ := by
  constructor
  · intro hv
    let i : Fin (genCount G) := ⟨0, by have := genCount_two_le G h; omega⟩
    let p := ArcPoint.first i
    let q := ArcPoint.last i
    have incident (a : ArcPoint (genCount G)) : BridgeIncident (cayleyBuild G) v
        s(BuildVertex.spine 1 a, BuildVertex.mark 1 a markerRoot) :=
      ⟨attachment_mem_actualBridges (cayleyGen G) 1 a, .spine 1 a, .mark 1 a markerRoot,
        rfl, (cayley_bridgeFree_reachable_iff h _ _).mpr (.inl ⟨hv, trivial⟩)⟩
    refine ⟨_, _, ?_, incident p, incident q⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨hx, _⟩ | ⟨hx, _⟩
    · have hpq := congrArg (fun a : ArcPoint (genCount G) => a.2.val) (BuildVertex.spine.inj hx).2
      simp [p, q, ArcPoint.first, ArcPoint.last] at hpq
    · cases hx
  · rintro ⟨e₁, e₂, hne, h₁, h₂⟩
    cases v with
    | mark g p z =>
      exact hne (((cayley_marker_bridgeIncident_iff h g p z _).mp h₁).trans
        ((cayley_marker_bridgeIncident_iff h g p z _).mp h₂).symm)
    | _ => trivial

/-- R9: automorphisms preserve the core in both directions. -/
theorem cayley_isCore_apply_iff (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (v : BuildVertex G (genCount G)) : (f v).IsCore ↔ v.IsCore := by
  have forward (e : cayleyBuild G ≃g cayleyBuild G) (x : BuildVertex G (genCount G))
      (hx : x.IsCore) : (e x).IsCore := by
    obtain ⟨a, b, hne, ha, hb⟩ := (cayley_isCore_iff_two_incident_bridges h x).mp hx
    exact (cayley_isCore_iff_two_incident_bridges h (e x)).mpr
      ⟨a.map e, b.map e, fun he => hne (Sym2.map.injective e.injective he), ha.map e, hb.map e⟩
  exact ⟨fun hv => by simpa using forward f.symm (f v) hv, forward f v⟩

/-- The spine vertices, excluding both ports and marker vertices. -/
def BuildVertex.IsSpine (v : BuildVertex G k) : Prop := ∃ g p, v = .spine g p

/-- The attachment root vertices, excluding non-root marker vertices. -/
def BuildVertex.IsRoot (v : BuildVertex G k) : Prop := ∃ g p, v = .mark g p markerRoot

def IsBridgeEndpoint {V : Type*} (H : SimpleGraph V) (v : V) : Prop :=
  ∃ w, s(v, w) ∈ actualBridges H

theorem cayley_bridgeEndpoint_iff (h : 3 ≤ Nat.card G) (v : BuildVertex G (genCount G)) :
    IsBridgeEndpoint (cayleyBuild G) v ↔ v.IsSpine ∨ v.IsRoot := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨g, p, he⟩ := (cayley_mem_actualBridges_iff h _).mp hw
    rcases Sym2.eq_iff.mp he with ⟨hv, _⟩ | ⟨hv, _⟩
    · exact .inl ⟨g, p, hv⟩
    · exact .inr ⟨g, p, hv⟩
  · rintro (⟨g, p, rfl⟩ | ⟨g, p, rfl⟩)
    · exact ⟨_, attachment_mem_actualBridges (cayleyGen G) g p⟩
    · exact ⟨.spine g p, Sym2.eq_swap ▸ attachment_mem_actualBridges (cayleyGen G) g p⟩

theorem isBridgeEndpoint_apply_iff {V : Type*} {H : SimpleGraph V}
    (f : H ≃g H) (v : V) : IsBridgeEndpoint H (f v) ↔ IsBridgeEndpoint H v := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨f.symm w, (map_mem_actualBridges_iff f _).mp (by simpa using hw)⟩
  · rintro ⟨w, hw⟩
    exact ⟨f w, by simpa only [Sym2.map_mk] using (map_mem_actualBridges_iff f _).mpr hw⟩

theorem cayley_isSpine_iff (h : 3 ≤ Nat.card G) (v : BuildVertex G (genCount G)) :
    v.IsSpine ↔ IsBridgeEndpoint (cayleyBuild G) v ∧ v.IsCore := by
  rw [cayley_bridgeEndpoint_iff h v]
  cases v <;> simp [BuildVertex.IsSpine, BuildVertex.IsRoot, BuildVertex.IsCore]

theorem cayley_isRoot_iff (h : 3 ≤ Nat.card G) (v : BuildVertex G (genCount G)) :
    v.IsRoot ↔ IsBridgeEndpoint (cayleyBuild G) v ∧ ¬ v.IsCore := by
  rw [cayley_bridgeEndpoint_iff h v]
  cases v <;> simp [BuildVertex.IsSpine, BuildVertex.IsRoot, BuildVertex.IsCore]

/-- R9: automorphisms preserve the spine endpoints. -/
theorem cayley_isSpine_apply_iff (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (v : BuildVertex G (genCount G)) : (f v).IsSpine ↔ v.IsSpine := by
  simp only [cayley_isSpine_iff h, isBridgeEndpoint_apply_iff f, cayley_isCore_apply_iff h f]

/-- R9: automorphisms preserve the marker roots. -/
theorem cayley_isRoot_apply_iff (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (v : BuildVertex G (genCount G)) : (f v).IsRoot ↔ v.IsRoot := by
  simp only [cayley_isRoot_iff h, isBridgeEndpoint_apply_iff f, cayley_isCore_apply_iff h f]

#print axioms cayleyBuild_connected
#print axioms build_mem_actualBridges_iff
#print axioms cayley_bridgeFree_reachable_iff
#print axioms cayley_marker_bridgeIncident_iff
#print axioms cayley_isCore_iff_two_incident_bridges
#print axioms cayley_isCore_apply_iff
#print axioms cayley_isSpine_apply_iff
#print axioms cayley_isRoot_apply_iff

end Frucht
