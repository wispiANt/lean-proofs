module

/- Adapted from Google DeepMind, PaperLib (Apache 2.0).
Only the factor-critical definition, characterizations and transport along
isomorphisms are used. The other sections and their imports have been omitted. -/
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` on `V` is *factor-critical* (also called *hypomatchable*) if for every
vertex `v : V`, the induced subgraph `G.induce ({v}ᶜ : Set V)` obtained by deleting `v` admits a
perfect matching. -/
def IsFactorCritical (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ M : (G.induce ({v}ᶜ : Set V)).Subgraph, M.IsPerfectMatching

/-- Definitional equality for `SimpleGraph.IsFactorCritical`. -/
theorem isFactorCritical_def (G : SimpleGraph V) :
    G.IsFactorCritical =
      ∀ v : V, ∃ M : (G.induce ({v}ᶜ : Set V)).Subgraph, M.IsPerfectMatching := rfl

/-- Logical characterization of `SimpleGraph.IsFactorCritical`. -/
@[simp, grind =]
theorem isFactorCritical_iff :
    G.IsFactorCritical ↔
      ∀ v : V, ∃ M : (G.induce ({v}ᶜ : Set V)).Subgraph, M.IsPerfectMatching := Iff.rfl

private def induceComplSingletonIso (e : G ≃g H) (v : V) :
    G.induce ({v}ᶜ : Set V) ≃g H.induce ({e v}ᶜ : Set W) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (by simpa using congrArg e h)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  map_rel_iff' := e.map_rel_iff

private lemma exists_isPerfectMatching_of_iso (e : G ≃g H)
    (h : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M.map e.toHom, (Subgraph.Iso.isMatching_map e).mpr hM.1, ?_⟩
  intro w
  exact ⟨e.symm w, hM.2 (e.symm w), e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve factor-criticality. -/
theorem Iso.isFactorCritical_iff (e : G ≃g H) :
    G.IsFactorCritical ↔ H.IsFactorCritical := by
  constructor
  · intro hG w
    exact exists_isPerfectMatching_of_iso (induceComplSingletonIso e.symm w).symm (hG (e.symm w))
  · intro hH v
    exact exists_isPerfectMatching_of_iso (induceComplSingletonIso e v).symm (hH (e v))
end SimpleGraph
