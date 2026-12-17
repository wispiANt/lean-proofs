module

-- Modified for this edition. Kept the Peng–Yan proposition and its expansion. Cast the denominator from natural numbers.

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2602_23801.ColoringDefs
public import Papers.arxiv_2602_23801.ForestDefs

import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.PathGraph

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

/-! ### 1. Open Conjectures -/

section OpenConjectures
/-- **Peng–Yan Conjecture** (Peng and Yan, `arXiv:2411.18743`, 2024; `conj:PY`): every proper
edge-coloring of an `n`-vertex graph with `δ(G) ≥ n / 2` contains a Hamilton cycle with at least
`n / 2 - o(n)` distinct colors. -/
def PengYanConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    n₀ ≤ n → (∀ v : Fin n, (n : ℝ) / ((2 : ℕ) : ℝ) ≤ G.degree v) →
      ∀ (k : ℕ) (χ : G.EdgeLabeling (Fin k)), G.IsProperEdgeColoring χ →
        ∃ (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle ∧
          (1 / ((2 : ℕ) : ℝ) - ε) * (n : ℝ) ≤ (walkColorCount p χ : ℝ)

lemma pengYanConjecture_def : PengYanConjecture =
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n₀ ≤ n → (∀ v : Fin n, (n : ℝ) / 2 ≤ G.degree v) →
        ∀ (k : ℕ) (χ : G.EdgeLabeling (Fin k)), G.IsProperEdgeColoring χ →
          ∃ (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle ∧
            (1 / 2 - ε) * (n : ℝ) ≤ (walkColorCount p χ : ℝ)) := (rfl)

end OpenConjectures
end Papers.arxiv_2602_23801
