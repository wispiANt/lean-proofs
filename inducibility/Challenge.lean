module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
namespace Inducibility
open Filter Topology Finset
open scoped Classical

variable {n : ℕ}

def missing (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :=
  (s.powersetCard 2).filter fun e => ∀ a ∈ e, ∀ b ∈ e, ¬ G.Adj a b

/-- The fraction of t-subsets inducing a clique with one edge removed. -/
def density (t : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (((univ.powersetCard t).filter fun s => (missing G s).card = 1).card : ℝ) /
    n.choose t

def edges (G : SimpleGraph (Fin n)) : ℝ :=
  1 - ((missing G univ).card : ℝ) / n.choose 2

/-- The feasible section from page 2, with no restriction on the hosts. -/
def feasible (t : ℕ) (x y : ℝ) : Prop :=
  ∃ (N : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (N i))),
    Tendsto N atTop atTop ∧ Tendsto (fun i => edges (G i)) atTop (𝓝 x) ∧
    Tendsto (fun i => density t (G i)) atTop (𝓝 y)

def profile (t : ℕ) (x : ℝ) := sSup {y | feasible t x y}

def peak (f : ℝ → ℝ) (x : ℝ) : Prop :=
  x ∈ Set.Ioo (0 : ℝ) 1 ∧
  (∃ r : ℝ, 0 < r ∧ ∀ y ∈ Set.Icc (0 : ℝ) 1, y ≠ x → |y - x| < r → f y < f x) ∧
  ∃ y ∈ Set.Icc (0 : ℝ) 1, f x < f y

/-- Balogh, Lidický and Luo, Conjecture 8, with strict non-global peaks. -/
theorem many_peaks (k : ℕ) (hk : 0 < k) :
    ∃ t : ℕ, 3 ≤ t ∧ ∃ x : Fin k → ℝ, Function.Injective x ∧
      ∀ i, peak (profile t) (x i) := by
  sorry

end Inducibility
