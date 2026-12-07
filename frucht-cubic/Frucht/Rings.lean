module

public import Frucht.Core

@[expose] public section

namespace Frucht

open SimpleGraph

universe u

variable {G : Type u} {k : ℕ}

/-- The vertices left after removing the spine from the core. -/
def ringVertices (G : Type u) (k : ℕ) : Set (BuildVertex G k) :=
  {v | v.IsCore ∧ ¬v.IsSpine}

/-- The induced graph on the ports. -/
def ringGraph (H : SimpleGraph (BuildVertex G k)) := H.induce (ringVertices G k)

/-- A port as a vertex of the induced graph. -/
def ringVertex (g : G) (p : RingPort k) : ringVertices G k :=
  ⟨.port g p, by simp [ringVertices, BuildVertex.IsCore, BuildVertex.IsSpine]⟩

theorem exists_ringVertex (v : ringVertices G k) : ∃ g p, v = ringVertex g p := by
  obtain ⟨v, hv⟩ := v
  cases v with
  | port g p => exact ⟨g, p, rfl⟩
  | spine g p => exact (hv.2 ⟨g, p, rfl⟩).elim
  | mark => exact hv.1.elim

/-- The group index of a vertex of the ring subgraph. -/
def ringIndex (v : ringVertices G k) : G :=
  match v.val with
  | .port g _ | .spine g _ | .mark g _ _ => g

variable [Group G]

/-- R10: the connected components of the induced graph are exactly the group-indexed rings. -/
theorem ringGraph_reachable_iff (s : Fin k → G) (v w : ringVertices G k) :
    (ringGraph (buildGraph s)).Reachable v w ↔ ringIndex v = ringIndex w := by
  constructor
  · have edge {a b : ringVertices G k} (h : (ringGraph (buildGraph s)).Adj a b) :
        ringIndex a = ringIndex b := by
      obtain ⟨g, p, rfl⟩ := exists_ringVertex a
      obtain ⟨j, q, rfl⟩ := exists_ringVertex b
      exact (show buildAdj s (.port g p) (.port j q) from h).1
    rintro ⟨walk⟩
    induction walk with
    | nil => rfl
    | cons h _ ih => exact (edge h).trans ih
  · obtain ⟨g, p, rfl⟩ := exists_ringVertex v
    obtain ⟨j, q, rfl⟩ := exists_ringVertex w
    change g = j → _
    rintro rfl
    let lift : BuildVertex G k → ringVertices G k
      | .port a r => ringVertex a r
      | _ => ringVertex g p
    let H := (ringGraph (buildGraph s)).comap lift
    have step (r : RingPort k) : H.Adj (.port g r) (.port g r.next) := ⟨rfl, Or.inl rfl⟩
    exact (ring_reachable H g step p q).map (Hom.comap lift _)

noncomputable section

variable [Finite G]

def cayleyRingIso (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G) :
    ringGraph (cayleyBuild G) ≃g ringGraph (cayleyBuild G) := by
  have port_iff (v : BuildVertex G (genCount G)) :
      f v ∈ ringVertices G (genCount G) ↔ v ∈ ringVertices G (genCount G) := by
    change (f v).IsCore ∧ ¬(f v).IsSpine ↔ v.IsCore ∧ ¬v.IsSpine
    rw [cayley_isCore_apply_iff h f, cayley_isSpine_apply_iff h f]
  refine f.induce ⟨fun v hv => (port_iff v).mpr hv, f.injective.injOn, ?_⟩
  intro v hv
  exact ⟨f.symm v, (port_iff _).mp (by simpa using hv), by simp⟩

def ringImage (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (g : G) : G :=
  ringIndex (cayleyRingIso h f (ringVertex g (⟨0, by have := genCount_two_le G h; omega⟩, false)))

theorem ringImage_port (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (g : G) (p : RingPort (genCount G)) : ∃ q, f (.port g p) = .port (ringImage h f g) q := by
  let e := cayleyRingIso h f
  let s := fun i => (genEquiv G i).val
  let z : RingPort (genCount G) := (⟨0, by have := genCount_two_le G h; omega⟩, false)
  have reachable := (ringGraph_reachable_iff s (ringVertex g z) (ringVertex g p)).mpr rfl
  have same := (ringGraph_reachable_iff s (e (ringVertex g z)) (e (ringVertex g p))).mp
    (reachable.map e.toHom)
  obtain ⟨j, q, hq⟩ := exists_ringVertex (e (ringVertex g p))
  rw [hq] at same
  exact ⟨q, (congrArg Subtype.val hq).trans (congrArg (fun a => BuildVertex.port a q) same.symm)⟩

theorem ringImage_left_inv (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (g : G) : ringImage h f.symm (ringImage h f g) = g := by
  let p : RingPort (genCount G) := (⟨0, by have := genCount_two_le G h; omega⟩, false)
  obtain ⟨q, hq⟩ := ringImage_port h f g p
  obtain ⟨r, hr⟩ := ringImage_port h f.symm (ringImage h f g) q
  rw [← hq, RelIso.symm_apply_apply] at hr
  exact (BuildVertex.port.inj hr).1.symm

/-- R10: a graph automorphism induces a permutation of the group indices of the rings. -/
def cayleyRingPerm (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G) : Equiv.Perm G where
  toFun := ringImage h f
  invFun := ringImage h f.symm
  left_inv := ringImage_left_inv h f
  right_inv := ringImage_left_inv h f.symm

/-- In coordinates, any port on the original ring maps to a port on the permuted ring. -/
theorem cayley_ringPerm_port (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (g : G) (p : RingPort (genCount G)) : ∃ q, f (.port g p) = .port (cayleyRingPerm h f g) q :=
  ringImage_port h f g p

/-- The image is the whole target ring, not just a subset of it. -/
theorem cayley_ringPerm_mem_iff (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (g : G) (v : BuildVertex G (genCount G)) :
    (∃ q, f v = .port (cayleyRingPerm h f g) q) ↔ ∃ p, v = .port g p := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨p, hp⟩ := ringImage_port h f.symm (ringImage h f g) q
    rw [ringImage_left_inv h f g] at hp
    change f v = .port (ringImage h f g) q at hq
    refine ⟨p, ?_⟩
    rw [← hp, ← hq, RelIso.symm_apply_apply]
  · rintro ⟨p, rfl⟩
    exact cayley_ringPerm_port h f g p

#print axioms ringGraph_reachable_iff
#print axioms cayleyRingPerm
#print axioms cayley_ringPerm_port
#print axioms cayley_ringPerm_mem_iff

end

end Frucht
