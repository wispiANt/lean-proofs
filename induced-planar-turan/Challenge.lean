module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Path

public section

/- Definitions reproduced from Google DeepMind's graph libraries and
   formalization of arXiv:2604.25829, Apache-2.0. -/
namespace SimpleGraph
open Complex Function Set
universe u_1 u_4
variable {V : Type u_1} {W : Type u_4}

section
-- Choose the standard metric on the underlying additive group for paths in the plane.
attribute [local instance 2000] SeminormedAddCommGroup.toPseudoMetricSpace
attribute [local instance 2000] NormedAddCommGroup.toSeminormedAddCommGroup Complex.instNormedAddCommGroup

/-- A **topological planar drawing** of an undirected simple graph `G` on `V` in `ℂ` consists of an
injective vertex placement `ν : V → ℂ` together with continuous paths `γ h : Path (ν u) (ν v)` for
every oriented adjacency `h : G.Adj u v` such that each `γ h` is injective on `unitInterval` and
reversal-symmetric in trace, no placed vertex lies in any open edge interior `γ h '' Set.Ioo 0 1`,
and distinct unoriented edges `s(u, v) ≠ s(u', v')` have disjoint open interiors. -/
def IsPlanarDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : unitInterval) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') →
        Disjoint (γ h '' Ioo (0 : unitInterval) 1) (γ h' '' Ioo (0 : unitInterval) 1)

end

/-- Existence of a drawing in the complex plane with disjoint edge interiors. -/
def IsTopologicallyPlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)), G.IsPlanarDrawing ν γ
/-- There is no induced embedding of H into G. -/
def IsInducedSubgraphFree (G : SimpleGraph V) (H : SimpleGraph W) : Prop := ¬ (H ⊴ G)
end SimpleGraph

open SimpleGraph
namespace Papers.arxiv_2604_25829
universe u_2
variable {W : Type u_2}

/-- The *induced planar Turán number* $\mathrm{ex}_{\mathcal{P}}(n, H^{\mathrm{ind}})$ is the
maximum number of edges in an induced-`H`-free topologically planar simple graph on `n` vertices
(equal to `0` if no induced-`H`-free topologically planar graph on `n` vertices exists). -/
@[expose] noncomputable def inducedPlanarExtremalNumber (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsTopologicallyPlanar ∧
    G.IsInducedSubgraphFree H ∧ G.edgeSet.ncard = m}

/-- Győri and Hama Karim, Conjecture 5.1, with natural-number division. -/
@[expose] def InducedPathSixPlanarTuranConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    inducedPlanarExtremalNumber n (pathGraph 6) =
      if n ≤ 19 then 3 * n - 6 else 50 * (n - 2) / 17 + 1

end Papers.arxiv_2604_25829

open Papers.arxiv_2604_25829
namespace PlanarTuran
variable {V : Type*} (F : SimpleGraph V)

/-- Gaps between the components give an induced embedding of any finite
linear forest into the natural-number ray. -/
def LinearOn (s : Set V) : Prop :=
  ∃ f : V → ℕ, Set.InjOn f s ∧ ∀ x ∈ s, ∀ y ∈ s,
    F.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x

/-- Adjacent to every other vertex. -/
def Universal (v : V) : Prop := ∀ x, x ≠ v → F.Adj v x

/-- No three vertices in the set are pairwise independent. -/
def Small (s : Set V) : Prop :=
  ∀ t : Finset V, (t : Set V) ⊆ s → ¬ F.IsNIndepSet 3 t

/-- A linear forest or the cone over a linear forest of independence number at most two. -/
def InClass : Prop :=
  LinearOn F Set.univ ∨ ∃ v, Universal F v ∧
    LinearOn F {x | x ≠ v} ∧ Small F {x | x ≠ v}

variable {F}
/-- An integer denominator for the positive rational gap 1/C. -/
def Gap (F : SimpleGraph V) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ n, C * inducedPlanarExtremalNumber n F + n ≤ C * (3*n)

/-- Equality at arbitrarily large orders. -/
def Often (F : SimpleGraph V) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, inducedPlanarExtremalNumber n F = 3*n-6

/-- The complete graph on five vertices with the edge {0,1} removed. -/
@[expose] def K5minus : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun a b : Fin 5 => s(a,b) ≠ s(0,1))

universe u_1
variable {W : Type u_1}

/-- For a fixed finite forbidden graph, characterize a linear gap, unbounded equality orders and equality at every order from six on. -/
theorem classification [Finite W] (F : SimpleGraph W) :
    (InClass F ↔ Gap F) ∧ (¬ InClass F ↔ Often F) ∧
    (¬ InClass F ↔ ∀ n ≥ 6, Papers.arxiv_2604_25829.inducedPlanarExtremalNumber n F = 3*n-6) := by
  sorry

/-- Universal edge inequality for all finite planar hosts with a positive rational gap. -/
theorem rational_gap_iff [Finite W] (F : SimpleGraph W) :
    InClass F ↔ ∃ c : ℚ, 0 < c ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.IsTopologicallyPlanar → G.IsInducedSubgraphFree F →
      (G.edgeSet.ncard : ℚ) ≤ (3-c)*Nat.card V := by
  sorry

/-- Equality at every sufficiently large order. -/
theorem eventually_iff [Finite W] (F : SimpleGraph W) :
    (∃ N, ∀ n ≥ N, inducedPlanarExtremalNumber n F = 3*n-6) ↔ ¬ InClass F := by
  sorry

/-- Equality for every order at least three, including both small-order exceptions. -/
theorem all_orders [Finite W] (F : SimpleGraph W) :
    (∀ n ≥ 3, inducedPlanarExtremalNumber n F = 3*n-6) ↔
    ¬ InClass F ∧ IsEmpty (F ≃g (⊤ : SimpleGraph (Fin 4))) ∧ IsEmpty (F ≃g K5minus) := by
  sorry

/-- The exact two-range statement of Conjecture 5.1. -/
theorem inducedPathSixPlanarTuran : InducedPathSixPlanarTuranConjecture := by
  sorry

/-- A single formula equivalent to the two ranges. -/
theorem exact_p6 (n : ℕ) (hn : 3 ≤ n) :
    inducedPlanarExtremalNumber n (pathGraph 6) = 50 * (n-2) / 17 + 1 := by
  sorry

end PlanarTuran
