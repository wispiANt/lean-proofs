module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Sort

@[expose] public section

namespace Frucht

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Exact-length simple paths in the remaining vertex set. Each step consumes its
current vertex, so even the final vertex cannot repeat an earlier one. -/
def hasPath (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat → Finset V → V → V → Bool
  | 0, s, a, b => decide (a ∈ s ∧ a = b)
  | k + 1, s, a, b => decide (a ∈ s ∧
      ∃ x ∈ s.erase a, G.Adj a x ∧ hasPath G k (s.erase a) x b = true)

omit [DecidableEq V] [DecidableEq W] in
theorem iso_mem_map (e : G ≃g H) (s : Finset V) (a : V) :
    e a ∈ s.map e.toEquiv.toEmbedding ↔ a ∈ s := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, h⟩
    exact e.injective h ▸ hx
  · exact fun h => ⟨a, h, rfl⟩

theorem iso_map_erase (e : G ≃g H) (s : Finset V) (a : V) :
    (s.erase a).map e.toEquiv.toEmbedding = (s.map e.toEquiv.toEmbedding).erase (e a) := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp only [iso_mem_map, Finset.mem_erase, e.injective.ne_iff]

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem hasPath_map (e : G ≃g H) (k : Nat) (s : Finset V) (a b : V) :
    hasPath H k (s.map e.toEquiv.toEmbedding) (e a) (e b) = hasPath G k s a b := by
  induction k generalizing s a with
  | zero => simp only [hasPath, iso_mem_map, e.injective.eq_iff]
  | succ k ih =>
      rw [Bool.eq_iff_iff]
      simp only [hasPath, decide_eq_true_eq]
      rw [iso_mem_map e, ← iso_map_erase e]
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨ha, _, ⟨x, hx, rfl⟩, hax, hxb⟩
        exact ⟨ha, x, hx, e.map_rel_iff.mp hax, (ih _ _).symm.trans hxb⟩
      · rintro ⟨ha, x, hx, hax, hxb⟩
        exact ⟨ha, e x, ⟨x, hx, rfl⟩, e.map_rel_iff.mpr hax, (ih _ _).trans hxb⟩

variable [Fintype V] [Fintype W]

def neighborPairs (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Finset (Finset V) :=
  ((Finset.univ.filter (G.Adj v)).powersetCard 2)

def pairHasPath (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (p : Finset V) (k : Nat) : Bool :=
  decide (∃ a ∈ p, ∃ b ∈ p, a ≠ b ∧ hasPath G k (Finset.univ.erase v) a b = true)

theorem pairHasPath_map (e : G ≃g H) (v : V) (p : Finset V) (k : Nat) :
    pairHasPath H (e v) (p.map e.toEquiv.toEmbedding) k = pairHasPath G v p k := by
  have huniv : Finset.univ.map e.toEquiv.toEmbedding = Finset.univ := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [iso_mem_map, Finset.mem_univ]
  rw [Bool.eq_iff_iff]
  simp only [pairHasPath, decide_eq_true_eq, Finset.mem_map]
  rw [← huniv, ← iso_map_erase e]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab, h⟩
    exact ⟨a, ha, b, hb, fun h' => hab (congrArg e h'), (hasPath_map e _ _ _ _).symm ▸ h⟩
  · rintro ⟨a, ha, b, hb, hab, h⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, fun h' => hab (e.injective h'),
      (hasPath_map e _ _ _ _).trans h⟩

-- Each eligible path uses k + 1 distinct vertices, not including v, so the
-- ascending search over k < card V includes every possible simple path length.
def pairLength (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (p : Finset V) : Nat :=
  match (List.range (Fintype.card V)).find? (pairHasPath G v p) with
  | some k => k + 2
  | none => Fintype.card V + 2

/-- One length per unordered pair of neighbors, sorted in increasing order. The
length is that of the shortest cycle using the two incident edges; the sentinel
`Fintype.card V + 2` means no such cycle. At a cubic vertex this is a triple.
Counting lengths in order keeps the definition reducible by the kernel. -/
def shortestCycleTriple (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : List Nat :=
  let lengths := (neighborPairs G v).val.map (pairLength G v)
  (List.range (Fintype.card V + 3)).flatMap fun k => List.replicate (lengths.count k) k

omit [DecidableEq V] [DecidableEq W] in
theorem neighborPairs_map (e : G ≃g H) (v : V) :
    (neighborPairs G v).map (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding =
      neighborPairs H (e v) := by
  have hn : (Finset.univ.filter (G.Adj v)).map e.toEquiv.toEmbedding =
      Finset.univ.filter (H.Adj (e v)) := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [iso_mem_map, Finset.mem_filter, Finset.mem_univ, true_and, e.map_rel_iff]
  rw [neighborPairs, neighborPairs, ← hn]
  exact (Finset.powersetCard_map _ _ _).symm

/-- Graph isomorphisms preserve the sorted shortest-cycle signature at a vertex. -/
theorem shortestCycleTriple_map (e : G ≃g H) (v : V) :
    shortestCycleTriple H (e v) = shortestCycleTriple G v := by
  have hp (p : Finset V) : pairLength H (e v) (p.map e.toEquiv.toEmbedding) =
      pairLength G v p := by
    have hb : pairHasPath H (e v) (p.map e.toEquiv.toEmbedding) = pairHasPath G v p :=
      funext (pairHasPath_map e v p)
    simp only [pairLength, Fintype.card_congr e.toEquiv, hb]
  have hm : (neighborPairs H (e v)).val.map (pairLength H (e v)) =
      (neighborPairs G v).val.map (pairLength G v) := by
    rw [← neighborPairs_map e v]
    change (((neighborPairs G v).val.map (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding).map
      (pairLength H (e v))) = _
    rw [Multiset.map_map]
    congr 1
    exact funext hp
  simp only [shortestCycleTriple, hm, ← Fintype.card_congr e.toEquiv]

#print axioms shortestCycleTriple_map

end Frucht
