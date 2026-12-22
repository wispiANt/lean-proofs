module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Statements only. The proofs are in `Solution.lean`, so every `sorry` here is
a placeholder. The definitions repeat those of the library word for word.

Frankl, Győri, He, Lv, Salia, Tompkins, Varga and Zhu, Extremal results for graphs
avoiding a rainbow subgraph, arXiv:2204.07567v3, p. 10, second open problem. For 2k
graphs without a rainbow path on four vertices they take an independent set of size
n(2k-1)/(4k-1) and 2k cliques of size n/(4k-1), one per color, each joined to the
independent set in its color, and suggest that this may be asymptotically optimal.
The objective in the preceding theorems is the product of the numbers of edges. -/

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace RainbowP4

variable {m n : ℕ}

/-- The vertices are listed in path order. Colors may overlap on any edge. -/
def Free (G : Fin m → SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃i j k⦄, i ≠ j → j ≠ k → i ≠ k →
  ∀ ⦃a b c d⦄, (G i).Adj a b → (G j).Adj b c → (G k).Adj c d →
    a ≠ c → a ≠ d → b ≠ d → False

def density (g : SimpleGraph (Fin n)) : ℝ :=
  2 * (g.edgeFinset.card : ℝ) / (n : ℝ)^2

def rate (m : ℕ) : ℝ := max (4 / (m : ℝ)^2) (1 / (2*(m : ℝ)-1))

def edgeProduct (G : Fin m → SimpleGraph (Fin n)) : ℕ := ∏ i, (G i).edgeFinset.card

/-- The largest product of edge counts over all systems without a rainbow path. -/
def maxEdgeProduct (m n : ℕ) : ℕ :=
  (univ.filter fun G : Fin m → SimpleGraph (Fin n) => Free G).sup edgeProduct

/-- The clique of color i has floor(n/(2m-1)) vertices. -/
def clique (m n : ℕ) (i : Fin m) : Finset (Fin n) :=
  univ.filter fun u => i.val * (n/(2*m-1)) ≤ u.val ∧ u.val < (i.val+1) * (n/(2*m-1))

/-- All vertices outside the cliques. -/
def independent (m n : ℕ) : Finset (Fin n) :=
  univ.filter fun u => m * (n/(2*m-1)) ≤ u.val

/-- The construction suggested in the paper, with m = 2k. -/
def proposed (m n : ℕ) (i : Fin m) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => u ∈ clique m n i ∧ (v ∈ clique m n i ∨ v ∈ independent m n)

/-- The limiting density for each color. -/
def limitDensity (m : ℕ) : ℝ := if m ≤ 6 then 4 / (m : ℝ)^2 else 1 / (2*(m : ℝ)-1)

/-- The suggested construction never has a rainbow path on four vertices. -/
theorem proposed_free (m n : ℕ) : Free (proposed m n) := by
  sorry

/-- The suggested construction for 2k colors is asymptotically optimal exactly when k ≥ 4. -/
theorem question {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n => (edgeProduct (proposed (2*k) n) : ℝ) / maxEdgeProduct (2*k) n) atTop (𝓝 1)
      ↔ 4 ≤ k := by
  sorry

/-- The sharp limit for every even m ≥ 2 and every m ≥ 7. -/
theorem maxEdgeProduct_tendsto (range : (Even m ∧ 2 ≤ m) ∨ 7 ≤ m) :
    Tendsto (fun n => (maxEdgeProduct m n : ℝ) / ((n : ℝ)^2)^m) atTop
      (𝓝 ((limitDensity m / 2)^m)) := by
  sorry

/-- A maximizing system exists and its product is within 4m/n of the sharp limit. -/
theorem product_theorem (hm : 2 ≤ m) (hn : 0 < n) (range : Even m ∨ 8 ≤ m) :
    ∃ G : Fin m → SimpleGraph (Fin n), Free G ∧
      (∀ H : Fin m → SimpleGraph (Fin n), Free H →
        ∏ i, density (H i) ≤ ∏ i, density (G i)) ∧
      |(∏ i, density (G i)) - rate m ^ m| ≤ (4 : ℝ)*m/n := by
  sorry

/-- The sharp seven-color product, with explicit finite error. -/
theorem seven (hn : 0 < n) :
    ∃ G : Fin 7 → SimpleGraph (Fin n), Free G ∧
      (∀ H : Fin 7 → SimpleGraph (Fin n), Free H →
        ∏ i, density (H i) ≤ ∏ i, density (G i)) ∧
      |(∏ i, density (G i)) - (1/13 : ℝ)^7| ≤ (4 : ℝ)*7/n := by
  sorry

end RainbowP4
