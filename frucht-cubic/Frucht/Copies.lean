module

public import Frucht.Core

@[expose] public section

namespace Frucht

universe u

variable {G : Type u} [Group G] [Finite G]

/-- The vertex set of the bridge-deleted component at a marker root. -/
def cayleyMarkerVerts (g : G) (p : ArcPoint (genCount G)) : Set (BuildVertex G (genCount G)) :=
  {v | (bridgeFree (cayleyBuild G)).Reachable (.mark g p markerRoot) v}

theorem mem_cayleyMarkerVerts_iff (h : 3 ≤ Nat.card G) (g : G) (p : ArcPoint (genCount G))
    (v : BuildVertex G (genCount G)) : v ∈ cayleyMarkerVerts g p ↔ ∃ z, v = .mark g p z := by
  change (bridgeFree (cayleyBuild G)).Reachable (.mark g p markerRoot) v ↔ _
  rw [cayley_bridgeFree_reachable_iff h]
  constructor
  · rintro (⟨hc, _⟩ | ⟨a, q, z, w, he, hv⟩)
    · exact hc.elim
    · obtain ⟨rfl, rfl, _⟩ := BuildVertex.mark.inj he
      exact ⟨w, hv⟩
  · rintro ⟨z, rfl⟩
    exact .inr ⟨g, p, markerRoot, z, rfl, rfl⟩

/-- The induced copy uses the original adjacency on the bridge-deleted component. -/
noncomputable abbrev cayleyMarkerCopy (g : G) (p : ArcPoint (genCount G)) :=
  (cayleyBuild G).induce (cayleyMarkerVerts g p)

def cayleyMarkerRoot (g : G) (p : ArcPoint (genCount G)) : cayleyMarkerVerts g p :=
  ⟨.mark g p markerRoot, SimpleGraph.Reachable.refl _⟩

/-- R12a, in the direction expected by `marker_copy_iso_existsUnique`. -/
noncomputable def cayleyMarkerCopyIso (h : 3 ≤ Nat.card G) (g : G) (p : ArcPoint (genCount G)) :
    cayleyMarkerCopy g p ≃g marker p.kind := by
  let put (z : MarkerVertex) : cayleyMarkerVerts g p :=
    ⟨.mark g p z, (mem_cayleyMarkerVerts_iff h g p _).mpr ⟨z, rfl⟩⟩
  have hp : Function.Bijective put := by
    constructor
    · intro x y e
      exact (BuildVertex.mark.inj (congrArg Subtype.val e)).2.2
    · intro v
      obtain ⟨z, hz⟩ := (mem_cayleyMarkerVerts_iff h g p v.val).mp v.property
      exact ⟨z, Subtype.ext hz.symm⟩
  let e : marker p.kind ≃g cayleyMarkerCopy g p :=
    { toEquiv := Equiv.ofBijective put hp
      map_rel_iff' := by
        intro x y
        change (g = g ∧ p = p ∧ (marker p.kind).Adj x y) ↔ _
        simp }
  exact e.symm

@[simp] theorem cayleyMarkerCopyIso_symm_val (h : 3 ≤ Nat.card G) (g : G)
    (p : ArcPoint (genCount G)) (z : MarkerVertex) :
    ((cayleyMarkerCopyIso h g p).symm z).val = .mark g p z := rfl

@[simp] theorem cayleyMarkerCopyIso_symm_root (h : 3 ≤ Nat.card G) (g : G)
    (p : ArcPoint (genCount G)) :
    (cayleyMarkerCopyIso h g p).symm markerRoot = cayleyMarkerRoot g p :=
  Subtype.ext (cayleyMarkerCopyIso_symm_val h g p markerRoot)

#print axioms mem_cayleyMarkerVerts_iff
#print axioms cayleyMarkerCopyIso
#print axioms cayleyMarkerCopyIso_symm_root

end Frucht
