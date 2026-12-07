module

public import Frucht.Build
public import Frucht.Markers2

@[expose] public section

namespace Frucht

open SimpleGraph

/-- A bridge must be an edge of the original graph. -/
def actualBridges {V : Type*} (H : SimpleGraph V) : Set (Sym2 V) :=
  {e | e ∈ H.edgeSet ∧ H.IsBridge e}

@[simp] theorem mem_actualBridges_pair {V : Type*} (H : SimpleGraph V) (u v : V) :
    s(u, v) ∈ actualBridges H ↔ H.Adj u v ∧ H.IsBridge s(u, v) := Iff.rfl

def deletePairHom {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    (f : H →g K) (hf : Function.Injective f) (a b : V) :
    H.deleteEdges {s(a, b)} →g K.deleteEdges {s(f a, f b)} where
  toFun := f
  map_rel' {x y} h := by
    obtain ⟨hxy, hne⟩ := deleteEdges_adj.mp h
    refine deleteEdges_adj.mpr ⟨f.map_rel hxy, ?_⟩
    simp only [Set.mem_singleton_iff] at hne ⊢
    exact fun h => hne (Sym2.map.injective hf (by simpa only [Sym2.map_mk] using h))

/-- Reachability after deleting a pair is transported in both directions by an isomorphism. -/
theorem delete_pair_reachable_iff {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    (f : H ≃g K) (a b x y : V) :
    (K.deleteEdges {s(f a, f b)}).Reachable (f x) (f y) ↔
      (H.deleteEdges {s(a, b)}).Reachable x y := by
  constructor
  · intro h
    have h' := h.map (deletePairHom f.symm.toHom f.symm.injective (f a) (f b))
    change (H.deleteEdges {s(f.symm (f a), f.symm (f b))}).Reachable
      (f.symm (f x)) (f.symm (f y)) at h'
    simpa using h'
  · exact Reachable.map (deletePairHom f.toHom f.injective a b)

/-- R1: In particular, an automorphism preserves the set of actual bridges. -/
theorem map_mem_actualBridges_iff {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    (f : H ≃g K) (e : Sym2 V) : e.map f ∈ actualBridges K ↔ e ∈ actualBridges H := by
  refine Sym2.ind (fun a b => ?_) e
  simp only [Sym2.map_mk, mem_actualBridges_pair, f.map_adj_iff, isBridge_iff,
    delete_pair_reachable_iff f]

variable {G : Type*} [Group G] {k : ℕ} (s₀ : Fin k → G)

/-- R2: The sole edge leaving a marker copy is a bridge. -/
theorem attachment_mem_actualBridges (g : G) (p : ArcPoint k) :
    s(BuildVertex.spine g p, BuildVertex.mark g p markerRoot) ∈
      actualBridges (buildGraph s₀) := by
  rw [mem_actualBridges_pair, isBridge_iff]
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  let D := (buildGraph s₀).deleteEdges {s(BuildVertex.spine g p, BuildVertex.mark g p markerRoot)}
  let inCopy (x : BuildVertex G k) := ∃ v : MarkerVertex, x = .mark g p v
  have step {x y : BuildVertex G k} (h : D.Adj x y) : inCopy x → inCopy y := by
    rintro ⟨v, rfl⟩
    obtain ⟨hxy, havoid⟩ := deleteEdges_adj.mp h
    rcases (mark_neighbors s₀ g p v y).mp hxy with ⟨w, _, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w, rfl⟩
    · exact (havoid (Set.mem_singleton_iff.mpr Sym2.eq_swap)).elim
  have stay {x y : BuildVertex G k} (w : D.Walk x y) : inCopy x → inCopy y := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (step h hx)
  intro h
  obtain ⟨w⟩ := h.symm
  obtain ⟨v, hv⟩ := stay w ⟨markerRoot, rfl⟩
  cases hv

def ringRank (p : RingPort k) : ℕ := 2 * p.1.val + if p.2 then 1 else 0

theorem ringRank_lt (p : RingPort k) : ringRank p < 2*k := by
  obtain ⟨i, b⟩ := p
  have hi := i.isLt
  cases b <;> simp [ringRank]
  omega

theorem ringRank_injective : Function.Injective (@ringRank k) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c <;> simp [ringRank] at h ⊢ <;> omega

theorem ringRank_next (p : RingPort k) :
    ringRank p.next = if ringRank p + 1 < 2*k then ringRank p + 1 else 0 := by
  obtain ⟨i, b⟩ := p
  have hi := i.isLt
  cases b with
  | false => simp [RingPort.next, ringRank, show 2 * i.val + 1 < 2*k by omega]
  | true =>
    by_cases h : i.val + 1 < k
    · simp [RingPort.next, RingPort.nextColor, ringRank, h,
        show 2 * i.val + 1 + 1 < 2*k by omega]
      omega
    · simp [RingPort.next, RingPort.nextColor, ringRank, h,
        show ¬ 2 * i.val + 1 + 1 < 2*k by omega]

theorem ring_next_not_bridge (hk : 2 ≤ k) (g : G) (p : RingPort k) :
    ¬ (buildGraph s₀).IsBridge s(BuildVertex.port g p, BuildVertex.port g p.next) := by
  let port : RingPort k → BuildVertex G k := BuildVertex.port g
  let D := (buildGraph s₀).deleteEdges {s(port p, port p.next)}
  have step (r : RingPort k) (hr : r ≠ p) : D.Reachable (port r) (port r.next) := by
    apply Adj.reachable
    refine deleteEdges_adj.mpr ⟨⟨rfl, Or.inl rfl⟩, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, port, BuildVertex.port.injEq, true_and]
    rintro (⟨he, _⟩ | ⟨he, he'⟩)
    · exact hr he
    · have hrev := congrArg RingPort.prev he'
      rw [RingPort.prev_next] at hrev
      exact RingPort.next_ne_prev hk p (he.symm.trans hrev)
  have stretch (r t : RingPort k) (hle : ringRank r ≤ ringRank t)
      (hsafe : ringRank p < ringRank r ∨ ringRank t ≤ ringRank p) :
      D.Reachable (port r) (port t) := by
    generalize hn : ringRank t - ringRank r = n
    induction n generalizing r with
    | zero =>
      have he : r = t := ringRank_injective (by omega)
      subst t
      exact ⟨.nil⟩
    | succ n ih =>
      have ht := ringRank_lt t
      have hnxt : ringRank r.next = ringRank r + 1 := by
        rw [ringRank_next, ite_eq_left (by omega)]
      have hr : r ≠ p := by
        intro he
        subst r
        omega
      exact (step r hr).trans (ih r.next (by omega) (by omega) (by omega))
  have hreach : D.Reachable (port p.next) (port p) := by
    by_cases hp : ringRank p + 1 < 2*k
    · have hnxt : ringRank p.next = ringRank p + 1 := by rw [ringRank_next, ite_eq_left hp]
      let last : RingPort k := (⟨k - 1, by omega⟩, true)
      have hl : ringRank last = 2*k - 1 := by
        simp [last, ringRank]
        omega
      have hw : ringRank last.next = 0 := by rw [ringRank_next, ite_eq_right (by omega)]
      have hne : last ≠ p := fun he => by rw [he] at hl; omega
      exact (stretch p.next last (by omega) (.inl (by omega))).trans
        ((step last hne).trans (stretch last.next p (by omega) (.inr le_rfl)))
    · have hnxt : ringRank p.next = 0 := by rw [ringRank_next, ite_eq_right hp]
      exact stretch p.next p (by omega) (.inr le_rfl)
  exact fun h => isBridge_iff.mp h hreach.symm

/-- R3: A ring edge has a bypass following the rest of its ring. -/
theorem ring_edge_not_bridge (hk : 2 ≤ k) {g h : G} {p q : RingPort k}
    (hadj : (buildGraph s₀).Adj (.port g p) (.port h q)) :
    ¬ (buildGraph s₀).IsBridge s(BuildVertex.port g p, BuildVertex.port h q) := by
  change g = h ∧ (q = p.next ∨ p = q.next) at hadj
  obtain ⟨rfl, rfl | rfl⟩ := hadj
  · exact ring_next_not_bridge s₀ hk _ _
  · rw [Sym2.eq_swap]
    exact ring_next_not_bridge s₀ hk _ _

/-- R6: Lift the marker's internal bypass to its copy in the built graph. -/
theorem marker_edge_not_bridge {g h : G} {p q : ArcPoint k} {u v : MarkerVertex}
    (hadj : (buildGraph s₀).Adj (.mark g p u) (.mark h q v)) :
    ¬ (buildGraph s₀).IsBridge s(BuildVertex.mark g p u, BuildVertex.mark h q v) := by
  change g = h ∧ p = q ∧ (marker p.kind).Adj u v at hadj
  obtain ⟨rfl, rfl, huv⟩ := hadj
  let f : marker p.kind →g buildGraph s₀ :=
    ⟨BuildVertex.mark g p, fun hxy => ⟨rfl, rfl, hxy⟩⟩
  have hf : Function.Injective f := fun _ _ he => (BuildVertex.mark.inj he).2.2
  exact fun hbridge => isBridge_iff.mp hbridge
    ((marker_edge_bypass p.kind u v huv).map (deletePairHom f hf u v))

#print axioms delete_pair_reachable_iff
#print axioms map_mem_actualBridges_iff
#print axioms attachment_mem_actualBridges
#print axioms ring_edge_not_bridge
#print axioms marker_edge_not_bridge

end Frucht
