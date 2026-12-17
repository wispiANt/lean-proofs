module

-- Modified for this edition. Kept the proper edge colouring section.

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Proper edge colorings and line-graph colorings -/

section ProperEdgeColoring

variable {V W α β : Type*}

/-- An edge labeling `c : G.EdgeLabeling α` is a *proper edge coloring* of `G` if every pair of
distinct incident edges (equivalently, adjacent vertices of `G.lineGraph`) receives distinct
colors. -/
def IsProperEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling α) : Prop :=
  ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂

/-- Definitional expansion of `SimpleGraph.IsProperEdgeColoring`. -/
lemma isProperEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsProperEdgeColoring c ↔ ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsProperEdgeColoring` via line-graph adjacency. -/
@[simp, grind =]
theorem isProperEdgeColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsProperEdgeColoring c ↔ ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- A labeling `c : G.EdgeLabeling α` is a proper edge coloring if and only if distinct edges
incident to any common vertex receive distinct colors. -/
theorem isProperEdgeColoring_iff_forall_adj {G : SimpleGraph V} {c : G.EdgeLabeling α} :
    G.IsProperEdgeColoring c ↔
      ∀ v w₁ w₂ (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂),
        c ⟨s(v, w₁), h₁⟩ = c ⟨s(v, w₂), h₂⟩ → w₁ = w₂ := by
  constructor
  · intro hc v w₁ w₂ h₁ h₂ hcol
    by_contra hne
    have hedge : (⟨s(v, w₁), h₁⟩ : G.edgeSet) ≠ ⟨s(v, w₂), h₂⟩ := by
      intro heq
      have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hne hw
      · exact G.loopless.irrefl v (hw ▸ h₁)
    exact hc (lineGraph_adj_iff_exists.2 ⟨hedge, v, Sym2.mem_mk_left v w₁, Sym2.mem_mk_left v w₂⟩)
      hcol
  · intro hc e₁ e₂ hadj hcol
    obtain ⟨hne, v, hv₁, hv₂⟩ := lineGraph_adj_iff_exists.1 hadj
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.1 hv₁
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.1 hv₂
    subst hw₁; subst hw₂
    have hw : w₁ = w₂ := hc v w₁ w₂ he₁ he₂ hcol
    subst hw
    exact hne rfl

/-- On the edgeless graph `⊥`, every edge labeling is vacuously a proper edge coloring. -/
theorem isProperEdgeColoring_bot (c : (⊥ : SimpleGraph V).EdgeLabeling α) :
    (⊥ : SimpleGraph V).IsProperEdgeColoring c := by
  intro e₁ _ _
  exact False.elim (by simpa using e₁.2)

/-- Post-composing a proper edge coloring with an injective map on colors yields a proper edge
coloring. -/
theorem IsProperEdgeColoring.compRight_of_injective {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsProperEdgeColoring (c.compRight f) :=
  fun _ _ hadj hcol ↦ hc hadj (hf hcol)

/-- Pulling back a proper edge coloring along an injective graph homomorphism yields a proper edge
coloring. -/
theorem IsProperEdgeColoring.pullback_of_injective {G : SimpleGraph V} {G' : SimpleGraph W}
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (f : G' →g G)
    (hf : Function.Injective f) : G'.IsProperEdgeColoring (c.pullback f) := by
  rw [isProperEdgeColoring_iff_forall_adj] at hc ⊢
  intro v w₁ w₂ h₁ h₂ hcol
  exact hf (hc (f v) (f w₁) (f w₂) (f.map_rel h₁) (f.map_rel h₂) hcol)

/-- Restricting a proper edge coloring of `G` to a subgraph `H ≤ G` yields a proper edge coloring
of `H`. -/
theorem IsProperEdgeColoring.mono {G H : SimpleGraph V} (h : H ≤ G) {c : G.EdgeLabeling α}
    (hc : G.IsProperEdgeColoring c) : H.IsProperEdgeColoring (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective (Hom.ofLE h) Function.injective_id

/-- The canonical equivalence between proper edge colorings of `G` with palette `α` and vertex
colorings of the line graph `G.lineGraph` with palette `α`. -/
def equivLineGraphColoring (G : SimpleGraph V) (α : Type*) :
    {c : G.EdgeLabeling α // G.IsProperEdgeColoring c} ≃ G.lineGraph.Coloring α where
  toFun c := Coloring.mk c.1 fun h ↦ c.2 h
  invFun C := ⟨(fun e ↦ C e : G.EdgeLabeling α), fun _ _ h ↦ C.valid h⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivLineGraphColoring_apply (G : SimpleGraph V) (α : Type*)
    (c : {c : G.EdgeLabeling α // G.IsProperEdgeColoring c}) (e : G.edgeSet) :
    G.equivLineGraphColoring α c e = c.1 e :=
  rfl

@[simp]
theorem equivLineGraphColoring_symm_apply (G : SimpleGraph V) (α : Type*)
    (C : G.lineGraph.Coloring α) (e : G.edgeSet) :
    ((G.equivLineGraphColoring α).symm C).1 e = C e :=
  rfl

/-- The line graph `G.lineGraph` is `k`-colorable if and only if `G` admits a proper edge coloring
with palette `Fin k`. -/
theorem colorable_lineGraph_iff_exists_isProperEdgeColoring {G : SimpleGraph V} {k : ℕ} :
    G.lineGraph.Colorable k ↔ ∃ c : G.EdgeLabeling (Fin k), G.IsProperEdgeColoring c := by
  constructor
  · rintro ⟨C⟩
    exact ⟨((G.equivLineGraphColoring (Fin k)).symm C).1,
      ((G.equivLineGraphColoring (Fin k)).symm C).2⟩
  · rintro ⟨c, hc⟩
    exact ⟨G.equivLineGraphColoring (Fin k) ⟨c, hc⟩⟩

end ProperEdgeColoring
end SimpleGraph
