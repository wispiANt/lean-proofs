module

public import Frucht.Build

@[expose] public section

namespace Frucht

universe u

variable {G : Type u} [Group G] {k : ℕ} (s : Fin k → G)

/-- The ports and spine vertices, excluding every marker vertex. -/
def BuildVertex.IsCore : BuildVertex G k → Prop
  | .mark .. => False
  | _ => True

/-- Keep the vertex type of the assembled graph, but isolate the marker vertices. -/
def coreGraph : SimpleGraph (BuildVertex G k) where
  Adj v w := (buildGraph s).Adj v w ∧ v.IsCore ∧ w.IsCore
  symm := ⟨fun _ _ ⟨h, hv, hw⟩ => ⟨h.symm, hw, hv⟩⟩
  loopless := ⟨fun _ h => (buildGraph s).loopless.irrefl _ h.1⟩

theorem coreGraph_le : coreGraph s ≤ buildGraph s := fun _ _ h => h.1

theorem ring_next (g : G) (p : RingPort k) :
    (buildGraph s).Adj (.port g p) (.port g p.next) := ⟨rfl, Or.inl rfl⟩

omit [Group G] in
/-- A walk between two ports in one ring, using only forward ring steps or their reverses. -/
theorem ring_reachable (H : SimpleGraph (BuildVertex G k)) (g : G)
    (step : ∀ p : RingPort k, H.Adj (.port g p) (.port g p.next)) (p q : RingPort k) :
    H.Reachable (.port g p) (.port g q) := by
  let zero : Fin k := ⟨0, Nat.zero_lt_of_lt p.1.isLt⟩
  have color (n : ℕ) (hn : n < k) : H.Reachable (.port g (zero, false)) (.port g (⟨n, hn⟩, false)) := by
    induction n with
    | zero => exact ⟨.nil⟩
    | succ n ih =>
      have hn' : n < k := by omega
      let j : Fin k := ⟨n, hn'⟩
      have h₁ : H.Adj (.port g (j, false)) (.port g (j, true)) := step (j, false)
      have h₂ : H.Adj (.port g (j, true)) (.port g (⟨n + 1, hn⟩, false)) := by
        simpa [RingPort.next, RingPort.nextColor, j, hn] using step (j, true)
      rcases ih hn' with ⟨w⟩
      exact ⟨w.append (.cons h₁ (.cons h₂ .nil))⟩
  have fromZero (r : RingPort k) : H.Reachable (.port g (zero, false)) (.port g r) := by
    obtain ⟨j, b⟩ := r
    have h := color j.val j.isLt
    cases b with
    | false => exact h
    | true =>
      obtain ⟨w⟩ := h
      exact ⟨w.append (.cons (step (j, false)) .nil)⟩
  exact (fromZero p).symm.trans (fromZero q)

/-- Positions along one full arc: outgoing port at zero, spine, then incoming port. -/
def arcVertex (g : G) (i : Fin k) (n : ℕ) : BuildVertex G k :=
  if n = 0 then .port g (i, false)
  else if h : n < i.val + 3 then .spine g ⟨i, ⟨n - 1, by omega⟩⟩
  else .port (g * s i) (i, true)

@[simp] theorem arcVertex_zero (g : G) (i : Fin k) :
    arcVertex s g i 0 = .port g (i, false) := by simp [arcVertex]

@[simp] theorem arcVertex_end (g : G) (i : Fin k) :
    arcVertex s g i (i.val + 3) = .port (g * s i) (i, true) := by simp [arcVertex]

theorem arcVertex_spine (g : G) (p : ArcPoint k) :
    arcVertex s g p.1 (p.2.val + 1) = .spine g p := by
  obtain ⟨i, j⟩ := p
  have h : j.val + 1 < i.val + 3 := by have := j.isLt; omega
  simp [arcVertex, h]

theorem arcVertex_core (g : G) (i : Fin k) (n : ℕ) :
    (arcVertex s g i n).IsCore := by
  unfold arcVertex
  split
  · trivial
  · split <;> trivial

theorem arc_step (g : G) (i : Fin k) (n : ℕ) (hn : n < i.val + 3) :
    (buildGraph s).Adj (arcVertex s g i n) (arcVertex s g i (n + 1)) := by
  by_cases h0 : n = 0
  · subst n
    have h : 1 < i.val + 3 := by omega
    simp [arcVertex, h, buildGraph, buildAdj, ArcPoint.first]
  by_cases hend : n + 1 = i.val + 3
  · have hv : n - 1 = i.val + 1 := by omega
    rw [hend, arcVertex_end]
    simp [arcVertex, h0, hn, buildGraph, buildAdj, ArcPoint.last, hv]
  · have hi : n + 1 < i.val + 3 := by omega
    simp [arcVertex, h0, hn, hi, buildGraph, buildAdj]
    omega

def intervalWalk {V : Type*} {H : SimpleGraph V} (v : ℕ → V) {a : ℕ}
    (d : ℕ) (step : ∀ n, a ≤ n → n < a + d → H.Adj (v n) (v (n + 1))) :
    H.Walk (v a) (v (a + d)) := by
  induction d with
  | zero => exact .nil
  | succ d ih =>
    exact (ih fun n ha hb => step n ha (by omega)).append
      (.cons (step (a + d) (by omega) (by omega)) .nil)

open scoped Sym2 in
theorem intervalWalk_edges {V : Type*} {H : SimpleGraph V} (v : ℕ → V) (a d : ℕ)
    (step : ∀ n, a ≤ n → n < a + d → H.Adj (v n) (v (n + 1))) :
    (intervalWalk v (a := a) d step).edges =
      (List.range d).map (fun j => s(v (a + j), v (a + j + 1))) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((intervalWalk v (a := a) d (fun n ha hb => step n ha (by omega))).append
      (.cons (step (a + d) (by omega) (by omega)) .nil)).edges = _
    simp [SimpleGraph.Walk.edges_append, ih, List.range_succ]

/-- Walk forward over any interval of one full arc. -/
def arcWalk {H : SimpleGraph (BuildVertex G k)} (g : G) (i : Fin k) {a b : ℕ}
    (hab : a ≤ b) (step : ∀ n, a ≤ n → n < b →
      H.Adj (arcVertex s g i n) (arcVertex s g i (n + 1))) :
    H.Walk (arcVertex s g i a) (arcVertex s g i b) := by
  have h : a + (b - a) = b := by omega
  simpa only [h] using intervalWalk (H := H) (arcVertex s g i) (a := a) (b - a) (by simpa only [h] using step)

theorem core_arc_step (g : G) (i : Fin k) (n : ℕ) (hn : n < i.val + 3) :
    (coreGraph s).Adj (arcVertex s g i n) (arcVertex s g i (n + 1)) :=
  ⟨arc_step s g i n hn, arcVertex_core s g i n, arcVertex_core s g i (n + 1)⟩

theorem core_ring_reachable (g : G) (p q : RingPort k) :
    (coreGraph s).Reachable (.port g p) (.port g q) :=
  ring_reachable (coreGraph s) g (fun r => ⟨ring_next s g r, trivial, trivial⟩) p q

theorem core_spine_reachable (g : G) (p : ArcPoint k) :
    (coreGraph s).Reachable (.port g (p.1, false)) (.spine g p) ∧
      (coreGraph s).Reachable (.spine g p) (.port (g * s p.1) (p.1, true)) := by
  have hp := p.2.isLt
  constructor
  · simpa only [arcVertex_zero, arcVertex_spine] using
      (show (coreGraph s).Reachable (arcVertex s g p.1 0) (arcVertex s g p.1 (p.2.val + 1)) from
        ⟨arcWalk s g p.1 (Nat.zero_le _) fun n _ hn => core_arc_step s g p.1 n (by omega)⟩)
  · simpa only [arcVertex_spine, arcVertex_end] using
      (show (coreGraph s).Reachable (arcVertex s g p.1 (p.2.val + 1)) (arcVertex s g p.1 (p.1.val + 3)) from
        ⟨arcWalk s g p.1 (by omega) fun n _ hn => core_arc_step s g p.1 n hn⟩)

theorem core_port_reachable (covers : ∀ a : G, a ≠ 1 → ∃ i, s i = a)
    (g h : G) (p q : RingPort k) : (coreGraph s).Reachable (.port g p) (.port h q) := by
  by_cases e : g = h
  · subst h
    exact core_ring_reachable s g p q
  obtain ⟨i, hi⟩ := covers (g⁻¹ * h) (by simpa [inv_mul_eq_one, eq_comm] using e)
  have he : g * s i = h := by rw [hi, ← mul_assoc, mul_inv_cancel, one_mul]
  have ha : (coreGraph s).Reachable (.port g (i, false)) (.port h (i, true)) := by
    rw [← he]
    simpa only [arcVertex_zero, arcVertex_end] using
      (show (coreGraph s).Reachable (arcVertex s g i 0) (arcVertex s g i (i.val + 3)) from
        ⟨arcWalk s g i (Nat.zero_le _) fun n _ hn => core_arc_step s g i n hn⟩)
  exact (core_ring_reachable s g p _).trans (ha.trans (core_ring_reachable s h _ q))

/-- C5: the Cayley core is connected without visiting any marker. -/
theorem cayley_core_reachable [Finite G] {v w : BuildVertex G (genCount G)}
    (hv : v.IsCore) (hw : w.IsCore) :
    (coreGraph (fun i => (genEquiv G i).val)).Reachable v w := by
  let t := fun i => (genEquiv G i).val
  have covers (a : G) (ha : a ≠ 1) : ∃ i, t i = a :=
    ⟨(genEquiv G).symm ⟨a, ha⟩, congrArg Subtype.val ((genEquiv G).apply_symm_apply ⟨a, ha⟩)⟩
  have toPort (x : BuildVertex G (genCount G)) (hx : x.IsCore) :
      ∃ g p, (coreGraph t).Reachable x (.port g p) := by
    cases x with
    | port g p => exact ⟨g, p, ⟨.nil⟩⟩
    | spine g p => exact ⟨g, (p.1, false), (core_spine_reachable t g p).1.symm⟩
    | mark => exact hx.elim
  obtain ⟨g, p, hp⟩ := toPort v hv
  obtain ⟨h, q, hq⟩ := toPort w hw
  exact hp.trans ((core_port_reachable t covers g h p q).trans hq.symm)

theorem orbit_pos [Finite G] (i : Fin k) (hi : s i ≠ 1) :
    1 < orderOf (s i) := by
  have hp := orderOf_pos (s i)
  have hn : orderOf (s i) ≠ 1 := fun h => hi (orderOf_eq_one_iff.mp h)
  omega

/-- The orbit indices before the first return give distinct source rings. -/
theorem orbit_source_inj (g : G) (i : Fin k) :
    Set.InjOn (fun n : ℕ => g * s i ^ n) (Set.Iio (orderOf (s i))) := by
  intro a ha b hb e
  exact pow_injOn_Iio_orderOf ha hb (mul_left_cancel e)

theorem orbit_return [Finite G] (g : G) (i : Fin k) (hi : s i ≠ 1)
    (H : SimpleGraph (BuildVertex G k))
    (ring : ∀ h (p : RingPort k), H.Adj (.port h p) (.port h p.next))
    (arc : ∀ m, 0 < m → m < orderOf (s i) → ∀ n, n < i.val + 3 →
      H.Adj (arcVertex s (g * s i ^ m) i n) (arcVertex s (g * s i ^ m) i (n + 1))) :
    H.Reachable (.port (g * s i) (i, true)) (.port g (i, false)) := by
  have hp := orbit_pos s i hi
  have run (m : ℕ) (hm : m < orderOf (s i)) :
      H.Reachable (.port (g * s i) (i, true)) (.port (g * s i ^ (m + 1)) (i, true)) := by
    induction m with
    | zero => simpa only [Nat.zero_add, pow_one] using
        (show H.Reachable (.port (g * s i) (i, true)) (.port (g * s i) (i, true)) from ⟨.nil⟩)
    | succ m ih =>
      let h := g * s i ^ (m + 1)
      have hr := ring_reachable H h (ring h) (i, true) (i, false)
      have hw : H.Reachable (.port h (i, false)) (.port (h * s i) (i, true)) := by
        simpa only [arcVertex_zero, arcVertex_end] using
          (show H.Reachable (arcVertex s h i 0) (arcVertex s h i (i.val + 3)) from
            ⟨arcWalk s h i (Nat.zero_le _) fun n _ hn => arc (m + 1) (by omega) hm n hn⟩)
      simpa only [h, pow_succ, mul_assoc] using (ih (by omega)).trans (hr.trans hw)
  have he : orderOf (s i) - 1 + 1 = orderOf (s i) := by omega
  have hw := run (orderOf (s i) - 1) (by omega)
  rw [he, pow_orderOf_eq_one, mul_one] at hw
  exact hw.trans (ring_reachable H g (ring g) (i, true) (i, false))

open scoped Sym2 in
/-- The edges allowed on the return leg of the closed orbit walk. -/
def orbitReturnEdges (g : G) (i : Fin k) : Set (Sym2 (BuildVertex G k)) :=
  {e | (∃ (h : G) (p : RingPort k), e = s(.port h p, .port h p.next)) ∨
    ∃ m, 0 < m ∧ m < orderOf (s i) ∧ ∃ n, n < i.val + 3 ∧
      e = s(arcVertex s (g * s i ^ m) i n, arcVertex s (g * s i ^ m) i (n + 1))}

open scoped Sym2 in
/-- R4: traverse the original full arc, then return using only ring edges and the
other arcs in the finite right-multiplication orbit of its color. -/
theorem arc_closed_walk [Finite G] (g : G) (i : Fin k) (hi : s i ≠ 1) :
    ∃ there : (buildGraph s).Walk (.port g (i, false)) (.port (g * s i) (i, true)),
      there.edges = (List.range (i.val + 3)).map
        (fun n => s(arcVertex s g i n, arcVertex s g i (n + 1))) ∧
      ((buildGraph s).deleteEdges (orbitReturnEdges s g i)ᶜ).Reachable
        (.port (g * s i) (i, true)) (.port g (i, false)) := by
  have step (n : ℕ) (_ : 0 ≤ n) (hn : n < 0 + (i.val + 3)) :=
    arc_step s g i n (by omega)
  let there := intervalWalk (arcVertex s g i) (i.val + 3) step
  have hend : arcVertex s g i (0 + (i.val + 3)) = .port (g * s i) (i, true) := by simp
  refine ⟨there.copy (arcVertex_zero s g i) hend, ?_, ?_⟩
  · rw [SimpleGraph.Walk.edges_copy]
    simpa only [Nat.zero_add] using intervalWalk_edges (arcVertex s g i) 0 (i.val + 3) step
  · apply orbit_return s g i hi
    · intro h p
      exact SimpleGraph.deleteEdges_adj.mpr ⟨ring_next s h p, by
        simpa only [Set.mem_compl_iff, not_not] using
          (show s(.port h p, .port h p.next) ∈ orbitReturnEdges s g i from Or.inl ⟨h, p, rfl⟩)⟩
    · intro m h0 hm n hn
      exact SimpleGraph.deleteEdges_adj.mpr ⟨arc_step s _ i n hn, by
        simpa only [Set.mem_compl_iff, not_not] using
          (show s(arcVertex s (g * s i ^ m) i n, arcVertex s (g * s i ^ m) i (n + 1)) ∈
            orbitReturnEdges s g i from Or.inr ⟨m, h0, hm, n, hn, rfl⟩)⟩

def arcIndex : BuildVertex G k → ℕ
  | .port _ (i, b) => if b then i.val + 3 else 0
  | .spine _ p => p.2.val + 1
  | .mark .. => 0

theorem arcIndex_vertex (g : G) (i : Fin k) (n : ℕ) (hn : n ≤ i.val + 3) :
    arcIndex (arcVertex s g i n) = n := by
  by_cases h0 : n = 0
  · subst n; rfl
  by_cases h : n < i.val + 3
  · simp [arcVertex, arcIndex, h0, h]; omega
  · have he : n = i.val + 3 := by omega
    rw [he, arcVertex_end]; rfl

theorem arcVertex_not_port (g h : G) (i : Fin k) (p : RingPort k)
    (n : ℕ) (hn : 0 < n) (hl : n < i.val + 3) : arcVertex s g i n ≠ .port h p := by
  simp [arcVertex, Nat.ne_of_gt hn, hl]

open scoped Sym2 in
theorem arc_edge_ne_ring (g h : G) (i : Fin k) (p : RingPort k)
    (n : ℕ) (hn : n < i.val + 3) :
    s(arcVertex s g i n, arcVertex s g i (n + 1)) ≠ s(.port h p, .port h p.next) := by
  intro e
  rcases Sym2.eq_iff.mp e with ⟨e₀,e₁⟩ | ⟨e₀,e₁⟩ <;>
    by_cases hz : n = 0
  · exact arcVertex_not_port s g h i _ (n + 1) (by omega) (by omega) e₁
  · exact arcVertex_not_port s g h i _ n (by omega) hn e₀
  · exact arcVertex_not_port s g h i _ (n + 1) (by omega) (by omega) e₁
  · exact arcVertex_not_port s g h i _ n (by omega) hn e₀

open scoped Sym2 in
theorem arc_edge_inj (g h : G) (i : Fin k) (n j : ℕ)
    (hn : n < i.val + 3) (hj : j < i.val + 3)
    (e : s(arcVertex s g i n, arcVertex s g i (n + 1)) =
      s(arcVertex s h i j, arcVertex s h i (j + 1))) : g = h ∧ n = j := by
  have idx (a b : ℕ) (ha : a ≤ i.val + 3) (hb : b ≤ i.val + 3)
      (e : arcVertex s g i a = arcVertex s h i b) : a = b := by
    simpa only [arcIndex_vertex s g i a ha, arcIndex_vertex s h i b hb] using congrArg arcIndex e
  rcases Sym2.eq_iff.mp e with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · have he := idx n j (by omega) (by omega) e₀
    subst j
    refine ⟨?_, rfl⟩
    by_cases hz : n = 0
    · subst n; simpa only [arcVertex_zero, BuildVertex.port.injEq, and_true] using e₀
    · simpa [arcVertex, hz, hn] using e₀
  · have h₀ := idx n (j + 1) (by omega) (by omega) e₀
    have h₁ := idx (n + 1) j (by omega) (by omega) e₁
    omega

open scoped Sym2 in
theorem arc_edge_not_mem_return (g : G) (i : Fin k)
    (n : ℕ) (hn : n < i.val + 3) :
    s(arcVertex s g i n, arcVertex s g i (n + 1)) ∉ orbitReturnEdges s g i := by
  rintro (⟨h, p, e⟩ | ⟨m, hm, hl, j, hj, e⟩)
  · exact arc_edge_ne_ring s g h i p n hn e
  · have he := (arc_edge_inj s g _ i n j hn hj e).1
    have hz : 0 < orderOf (s i) := by omega
    have eq : 0 = m := orbit_source_inj s g i hz hl (by simpa only [pow_zero, mul_one] using he)
    omega

open scoped Sym2 in
/-- R5 for an indexed edge: go back to the tail, around the orbit in reverse,
then back from the head, with the tested step omitted. -/
theorem arc_edge_not_isBridge [Finite G] (g : G) (i : Fin k) (hi : s i ≠ 1)
    (n : ℕ) (hn : n < i.val + 3) :
    ¬ (buildGraph s).IsBridge s(arcVertex s g i n, arcVertex s g i (n + 1)) := by
  let e := s(arcVertex s g i n, arcVertex s g i (n + 1))
  let H := (buildGraph s).deleteEdges {e}
  have step (j : ℕ) (hj : j < i.val + 3) (hne : j ≠ n) :
      H.Adj (arcVertex s g i j) (arcVertex s g i (j + 1)) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨arc_step s g i j hj, ?_⟩
    intro h
    exact hne (arc_edge_inj s g g i j n hj hn (Set.mem_singleton_iff.mp h)).2
  have pre : H.Walk (.port g (i, false)) (arcVertex s g i n) := by
    simpa only [arcVertex_zero] using
      (show H.Walk (arcVertex s g i 0) (arcVertex s g i n) from
        arcWalk s g i (Nat.zero_le _) fun j _ hj => step j (by omega) (by omega))
  have post : H.Walk (arcVertex s g i (n + 1)) (.port (g * s i) (i, true)) := by
    simpa only [arcVertex_end] using
      (show H.Walk (arcVertex s g i (n + 1)) (arcVertex s g i (i.val + 3)) from
        arcWalk s g i (by omega) fun j hj hl => step j hl (by omega))
  have sub : (buildGraph s).deleteEdges (orbitReturnEdges s g i)ᶜ ≤ H := by
    intro v w h
    obtain ⟨ha, hr⟩ := SimpleGraph.deleteEdges_adj.mp h
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ha, ?_⟩
    intro he
    have he' := Set.mem_singleton_iff.mp he
    rw [he'] at hr
    exact hr (arc_edge_not_mem_return s g i n hn)
  obtain ⟨_, _, returnWalk⟩ := arc_closed_walk s g i hi
  have back := (returnWalk.mono sub).symm
  intro hb
  exact SimpleGraph.isBridge_iff.mp hb
    (pre.reachable.symm.trans (back.trans post.reachable.symm))

theorem arcVertex_prev (g : G) (p : ArcPoint k) :
    arcVertex s g p.1 p.2.val = spinePrev g p := by
  have h : p.2.val < p.1.val + 3 := by have := p.2.isLt; omega
  by_cases hz : p.2.val = 0 <;> simp [arcVertex, spinePrev, hz, h]

theorem arcVertex_next (g : G) (p : ArcPoint k) :
    arcVertex s g p.1 (p.2.val + 2) = spineNext s g p := by
  have hp := p.2.isLt
  by_cases he : p.2.val = p.1.val + 1
  · have hh : p.2.val + 2 = p.1.val + 3 := by omega
    rw [hh, arcVertex_end]
    simp [spineNext, he]
  · have hh : p.2.val + 2 < p.1.val + 3 := by omega
    simp [arcVertex, spineNext, he, hh]

open scoped Sym2 in
/-- R5 on the built graph: a spine neighbor other than its attached root
cannot form a bridge, including at either port. -/
theorem spine_edge_not_isBridge [Finite G] (g : G) (p : ArcPoint k) (hi : s p.1 ≠ 1)
    {v : BuildVertex G k} (hv : (buildGraph s).Adj (.spine g p) v)
    (hroot : v ≠ .mark g p markerRoot) : ¬ (buildGraph s).IsBridge s(.spine g p, v) := by
  have hp := p.2.isLt
  rcases (spine_neighbors s g p v).mp hv with rfl | rfl | he
  · have h := arc_edge_not_isBridge s g p.1 hi p.2.val (by omega)
    rw [arcVertex_prev, arcVertex_spine, Sym2.eq_swap] at h
    exact h
  · have h := arc_edge_not_isBridge s g p.1 hi (p.2.val + 1) (by omega)
    rw [show p.2.val + 1 + 1 = p.2.val + 2 from rfl, arcVertex_spine, arcVertex_next] at h
    exact h
  · exact (hroot he).elim

#print axioms cayley_core_reachable
#print axioms arc_closed_walk
#print axioms spine_edge_not_isBridge

end Frucht
