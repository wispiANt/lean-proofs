module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! All definitions used in the statements. `Challenge.lean` repeats them in the
same order and with the same imports, because the hidden proof terms and instance
paths that Lean chooses depend on the module. -/

open Finset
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

end RainbowP4
