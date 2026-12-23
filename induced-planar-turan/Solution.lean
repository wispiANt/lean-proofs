module

public import InducedPlanar.Results

public section
open SimpleGraph Papers.arxiv_2604_25829
namespace PlanarTuran

variable {W : Type*}

/-- For a fixed finite forbidden graph, characterize a linear gap, unbounded equality orders and equality at every order from six on. -/
theorem classification [Finite W] (F : SimpleGraph W) :
    (InClass F ↔ Gap F) ∧ (¬ InClass F ↔ Often F) ∧
    (¬ InClass F ↔ ∀ n ≥ 6, Papers.arxiv_2604_25829.inducedPlanarExtremalNumber n F = 3*n-6) :=
  classification_proof F

/-- Universal edge inequality for all finite planar hosts with a positive rational gap. -/
theorem rational_gap_iff [Finite W] (F : SimpleGraph W) :
    InClass F ↔ ∃ c : ℚ, 0 < c ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      G.IsTopologicallyPlanar → G.IsInducedSubgraphFree F →
      (G.edgeSet.ncard : ℚ) ≤ (3-c)*Nat.card V :=
  rational_gap_iff_proof F

/-- Equality at every sufficiently large order. -/
theorem eventually_iff [Finite W] (F : SimpleGraph W) :
    (∃ N, ∀ n ≥ N, inducedPlanarExtremalNumber n F = 3*n-6) ↔ ¬ InClass F :=
  eventually_iff_proof F

/-- Equality for every order at least three, including both small-order exceptions. -/
theorem all_orders [Finite W] (F : SimpleGraph W) :
    (∀ n ≥ 3, inducedPlanarExtremalNumber n F = 3*n-6) ↔
    ¬ InClass F ∧ IsEmpty (F ≃g (⊤ : SimpleGraph (Fin 4))) ∧ IsEmpty (F ≃g K5minus) :=
  all_orders_proof F

/-- The exact two-range statement of Conjecture 5.1. -/
theorem inducedPathSixPlanarTuran : InducedPathSixPlanarTuranConjecture :=
  inducedPathSixPlanarTuran_proof

/-- A single formula equivalent to the two ranges. -/
theorem exact_p6 (n : ℕ) (hn : 3 ≤ n) :
    inducedPlanarExtremalNumber n (pathGraph 6) = 50 * (n-2) / 17 + 1 :=
  exact_p6_proof n hn

end PlanarTuran
