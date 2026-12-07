module

public import Frucht.Gens
public import Frucht.Markers

@[expose] public section

namespace Frucht

universe u

/-- An arc position includes its color; color `i` has `i.val + 2` spine vertices. -/
abbrev ArcPoint (k : ℕ) := Σ i : Fin k, Fin (i.val + 2)

/-- Ports encode the cyclic order `out₀, in₀, out₁, in₁, …` by a color and an incoming flag. -/
abbrev RingPort (k : ℕ) := Fin k × Bool

inductive BuildVertex (G : Type u) (k : ℕ) where
  | port (g : G) (p : RingPort k)
  | spine (g : G) (p : ArcPoint k)
  | mark (g : G) (p : ArcPoint k) (v : MarkerVertex)
  deriving Fintype

namespace ArcPoint

variable {k : ℕ}

def first (i : Fin k) : ArcPoint k := ⟨i, ⟨0, by omega⟩⟩

def last (i : Fin k) : ArcPoint k := ⟨i, ⟨i.val + 1, by omega⟩⟩

def kind (p : ArcPoint k) : MarkerKind := if p.2.val = 0 then .a else .b

theorem eq_of_vals {p q : ArcPoint k} (hc : p.1 = q.1) (hn : p.2.val = q.2.val) :
    p = q := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  change i = j at hc
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hn)

end ArcPoint

namespace RingPort

variable {k : ℕ}

def nextColor (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, by have := i.isLt; omega⟩

def prevColor (i : Fin k) : Fin k :=
  if i.val = 0 then ⟨k - 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

theorem prev_nextColor (i : Fin k) : prevColor (nextColor i) = i := by
  apply Fin.ext
  unfold nextColor
  split <;> simp [prevColor] <;> omega

theorem next_prevColor (i : Fin k) : nextColor (prevColor i) = i := by
  have := i.isLt
  apply Fin.ext
  unfold prevColor
  split <;> simp [nextColor] <;> split <;> simp_all <;> omega

def next (p : RingPort k) : RingPort k :=
  if p.2 then (nextColor p.1, false) else (p.1, true)

def prev (p : RingPort k) : RingPort k :=
  if p.2 then (p.1, false) else (prevColor p.1, true)

@[simp] theorem prev_next (p : RingPort k) : prev (next p) = p := by
  obtain ⟨i, b⟩ := p
  cases b <;> simp [prev, next, prev_nextColor]

@[simp] theorem next_prev (p : RingPort k) : next (prev p) = p := by
  obtain ⟨i, b⟩ := p
  cases b <;> simp [prev, next, next_prevColor]

theorem next_ne_self (p : RingPort k) : next p ≠ p := by
  obtain ⟨i, b⟩ := p
  cases b <;> simp [next]

theorem next_ne_prev (hk : 2 ≤ k) (p : RingPort k) : next p ≠ prev p := by
  obtain ⟨i, b⟩ := p
  have hi := i.isLt
  intro h
  have hv := congrArg (fun q : RingPort k => q.1.val) h
  cases b with
  | false =>
    change i.val = (prevColor i).val at hv
    unfold prevColor at hv
    split at hv <;> simp only [Fin.val_mk] at hv <;> omega
  | true =>
    change (nextColor i).val = i.val at hv
    unfold nextColor at hv
    split at hv <;> simp only [Fin.val_mk] at hv <;> omega

end RingPort

section Build

variable {G : Type u} [Group G] {k : ℕ} (s : Fin k → G)

/-- The adjacency has one clause for each allowed pair of tags. -/
def buildAdj : BuildVertex G k → BuildVertex G k → Prop
  | .port g p, .port h q => g = h ∧ (q = p.next ∨ p = q.next)
  | .spine g p, .spine h q => g = h ∧ p.1 = q.1 ∧
      (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
  | .port h q, .spine g p | .spine g p, .port h q =>
      if q.2 then h = g * s q.1 ∧ p = ArcPoint.last q.1
      else h = g ∧ p = ArcPoint.first q.1
  | .spine g p, .mark h q v | .mark h q v, .spine g p =>
      g = h ∧ p = q ∧ v = markerRoot
  | .mark g p v, .mark h q w => g = h ∧ p = q ∧ (marker p.kind).Adj v w
  | _, _ => False

theorem buildAdj_symm : Std.Symm (buildAdj s) := by
  constructor
  intro v w h
  cases v <;> cases w <;> simp only [buildAdj] at h ⊢ <;> try assumption
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · obtain ⟨rfl, rfl, hv⟩ := h
    exact ⟨rfl, rfl, hv.symm⟩

theorem buildAdj_ne {v w : BuildVertex G k} (h : buildAdj s v w) : v ≠ w := by
  rintro rfl
  cases v <;> simp only [buildAdj] at h
  · exact RingPort.next_ne_self _ (h.2.elim Eq.symm Eq.symm)
  · rcases h.2.2 with hh | hh <;> omega
  · exact (marker _).loopless.irrefl _ h.2.2

def buildGraph : SimpleGraph (BuildVertex G k) where
  Adj := buildAdj s
  symm := buildAdj_symm s
  loopless := ⟨fun _ h => buildAdj_ne s h rfl⟩

/-- The spine end attached to a port, with the source index recovered also at an incoming port. -/
def portSpine (g : G) (p : RingPort k) : BuildVertex G k :=
  if p.2 then .spine (g * (s p.1)⁻¹) (ArcPoint.last p.1)
  else .spine g (ArcPoint.first p.1)

theorem port_adj_spine (h : G) (q : RingPort k) (g : G) (p : ArcPoint k) :
    (buildGraph s).Adj (.port h q) (.spine g p) ↔ .spine g p = portSpine s h q := by
  change buildAdj s (.port h q) (.spine g p) ↔ _
  obtain ⟨i, b⟩ := q
  cases b <;> simp [buildAdj, portSpine, eq_mul_inv_iff_mul_eq, eq_comm]

theorem port_neighbors (g : G) (p : RingPort k) (v : BuildVertex G k) :
    (buildGraph s).Adj (.port g p) v ↔
      v = .port g p.next ∨ v = .port g p.prev ∨ v = portSpine s g p := by
  have hback (q : RingPort k) : p = q.next ↔ q = p.prev := by
    constructor
    · intro h
      rw [h, RingPort.prev_next]
    · intro h
      rw [h, RingPort.next_prev]
  cases v with
  | port h q =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [buildGraph, buildAdj, portSpine, hback] <;> grind
  | spine h q =>
    rw [port_adj_spine]
    simp
  | mark h q w =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [buildGraph, buildAdj, portSpine]

/-- Previous neighbor along the full path, including the outgoing port. -/
def spinePrev (g : G) (p : ArcPoint k) : BuildVertex G k :=
  if h : p.2.val = 0 then .port g (p.1, false)
  else .spine g ⟨p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩⟩

/-- Next neighbor along the full path, including the incoming port. -/
def spineNext (g : G) (p : ArcPoint k) : BuildVertex G k :=
  if h : p.2.val = p.1.val + 1 then .port (g * s p.1) (p.1, true)
  else .spine g ⟨p.1, ⟨p.2.val + 1, by have := p.2.isLt; omega⟩⟩

theorem point_eq_iff {p q : ArcPoint k} :
    p = q ↔ p.1 = q.1 ∧ p.2.val = q.2.val :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => ArcPoint.eq_of_vals h.1 h.2⟩

theorem spine_neighbors (g : G) (p : ArcPoint k) (v : BuildVertex G k) :
    (buildGraph s).Adj (.spine g p) v ↔
      v = spinePrev g p ∨ v = spineNext s g p ∨ v = .mark g p markerRoot := by
  have hp := p.2.isLt
  by_cases h0 : p.2.val = 0 <;> by_cases hlast : p.2.val = p.1.val + 1 <;>
    cases v with
    | port h q =>
      obtain ⟨i, b⟩ := q
      cases b <;>
        simp [buildGraph, buildAdj, spinePrev, spineNext, h0, hlast, point_eq_iff,
          ArcPoint.first, ArcPoint.last] <;> grind
    | spine h q =>
      simp [buildGraph, buildAdj, spinePrev, spineNext, h0, hlast, point_eq_iff] <;> grind
    | mark h q w =>
      simp [buildGraph, buildAdj, spinePrev, spineNext, h0, hlast, point_eq_iff] <;> grind

/-- At a marker the only possible external neighbor is the spine at its root. -/
theorem mark_neighbors (g : G) (p : ArcPoint k) (w : MarkerVertex) (v : BuildVertex G k) :
    (buildGraph s).Adj (.mark g p w) v ↔
      (∃ z, (marker p.kind).Adj w z ∧ v = .mark g p z) ∨
        (w = markerRoot ∧ v = .spine g p) := by
  cases v <;> simp [buildGraph, buildAdj] <;> grind

open scoped Classical in
theorem degree_of_neighbors {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V)
    (t : Finset V) (ht : ∀ w, H.Adj v w ↔ w ∈ t) : H.degree v = t.card := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight ht)

open scoped Classical in
theorem degree_three_of_neighbors {V : Type*} [Fintype V] (H : SimpleGraph V)
    (v a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : ∀ w, H.Adj v w ↔ w = a ∨ w = b ∨ w = c) : H.degree v = 3 := by
  rw [degree_of_neighbors H v {a, b, c} (by simpa using ht)]
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

open scoped Classical in
theorem build_cubic [Fintype G] (hk : 2 ≤ k) (v : BuildVertex G k) :
    (buildGraph s).degree v = 3 := by
  cases v with
  | port g p =>
    refine degree_three_of_neighbors _ _ _ _ _ ?_ ?_ ?_ (port_neighbors s g p)
    · simpa using RingPort.next_ne_prev hk p
    · obtain ⟨i, b⟩ := p
      cases b <;> simp [portSpine]
    · obtain ⟨i, b⟩ := p
      cases b <;> simp [portSpine]
  | spine g p =>
    refine degree_three_of_neighbors _ _ _ _ _ ?_ ?_ ?_ (spine_neighbors s g p)
    · have hp := p.2.isLt
      by_cases h0 : p.2.val = 0 <;> by_cases hlast : p.2.val = p.1.val + 1 <;>
        simp [spinePrev, spineNext, h0, hlast] <;> omega
    · unfold spinePrev
      split <;> simp
    · unfold spineNext
      split <;> simp
  | mark g p w =>
    let e : MarkerVertex ↪ BuildVertex G k :=
      ⟨.mark g p, fun _ _ h => (BuildVertex.mark.inj h).2.2⟩
    let t := ((marker p.kind).neighborFinset w).map e
    have ht (v : BuildVertex G k) : v ∈ t ↔ ∃ z, (marker p.kind).Adj w z ∧ v = .mark g p z := by
      simp [t, Finset.mem_map, eq_comm]
      rfl
    have hcard : t.card = (marker p.kind).degree w := Finset.card_map _
    by_cases hw : w = markerRoot
    · subst w
      rw [degree_of_neighbors _ _ (insert (.spine g p) t) (by
        intro v
        rw [mark_neighbors, Finset.mem_insert, ht]
        simp [or_comm])]
      rw [Finset.card_insert_of_notMem (by simp [ht]), hcard, marker_root_degree]
    · rw [degree_of_neighbors _ _ t (by intro v; rw [mark_neighbors, ht]; simp [hw]), hcard]
      cases w with
      | none => exact (hw rfl).elim
      | some w => rw [marker_old_degree, witness12_degree]

end Build

/-- The graph used for groups of order at least three, with one color for each nonidentity element. -/
noncomputable def cayleyBuild (G : Type u) [Group G] [Finite G] :
    SimpleGraph (BuildVertex G (genCount G)) := buildGraph (fun i => (genEquiv G i).val)

open scoped Classical in
theorem cayleyBuild_cubic (G : Type u) [Group G] [Finite G] (h : 3 ≤ Nat.card G)
    (v : BuildVertex G (genCount G)) : Nat.card ((cayleyBuild G).neighborSet v) = 3 := by
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  exact build_cubic _ (genCount_two_le G h) v

#print axioms buildAdj_ne
#print axioms port_adj_spine
#print axioms cayleyBuild
#print axioms port_neighbors
#print axioms spine_neighbors
#print axioms mark_neighbors
#print axioms build_cubic
#print axioms cayleyBuild_cubic

end Frucht
