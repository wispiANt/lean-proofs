module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Sigma

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Equiv.Fin.Rotate

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
namespace YK3

open Finset

variable {V : Type*}

/-- `x 0 → x 1 → ⋯ → x (k - 1) → x 0` is a directed `k`-cycle on `k` distinct vertices
(`finRotate k i` is `i + 1`, and `0` for the last `i`). -/
def IsDirCycle (D : Digraph V) {k : ℕ} (x : Fin k → V) : Prop :=
  Function.Injective x ∧ ∀ i, D.Adj (x i) (x (finRotate k i))

/-- The arc set of the cycle `x 0 → x 1 → ⋯ → x (k - 1) → x 0`. -/
def cycleArcs [DecidableEq V] {k : ℕ} (x : Fin k → V) : Finset (V × V) :=
  univ.image fun i => (x i, x (finRotate k i))

/-- `U` meets every directed `k`-cycle in at least one arc. -/
def IsCover (k : ℕ) (D : Digraph V) (U : Finset (V × V)) : Prop :=
  ∀ x : Fin k → V, IsDirCycle D x → ∃ i, (x i, x (finRotate k i)) ∈ U

/-- `P` is a family of arc sets of directed `k`-cycles, pairwise arc-disjoint. -/
def IsPacking [DecidableEq V] (k : ℕ) (D : Digraph V) (P : Finset (Finset (V × V))) : Prop :=
  (∀ C ∈ P, ∃ x : Fin k → V, IsDirCycle D x ∧ C = cycleArcs x) ∧
    (P : Set (Finset (V × V))).PairwiseDisjoint id

/-- `τ_k`: the fewest arcs meeting every directed `k`-cycle. -/
noncomputable def tau (k : ℕ) (D : Digraph V) : ℕ := sInf {n | ∃ U, IsCover k D U ∧ U.card = n}

/-- `ν_k`: the most pairwise arc-disjoint directed `k`-cycles. -/
noncomputable def nu [Fintype V] [DecidableEq V] (k : ℕ) (D : Digraph V) : ℕ := by
  classical exact ((univ : Finset (Finset (Finset (V × V)))).filter (IsPacking k D)).sup card

open scoped Classical
noncomputable section

def Oriented (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ ∀ u v, D.Adj u v → ¬ D.Adj v u

variable [DecidableEq V]

/-- A finite support of cycle arc sets with nonnegative weights and unit capacities. -/
def Fractional (k : ℕ) (D : Digraph V) (P : Finset (Finset (V × V)))
    (w : Finset (V × V) → ℝ) : Prop :=
  (∀ A ∈ P, ∃ x : Fin k → V, IsDirCycle D x ∧ A = cycleArcs x) ∧
  (∀ A ∈ P, 0 ≤ w A) ∧ ∀ e, (∑ A ∈ P, if e ∈ A then w A else 0) ≤ 1

/-- For some b > 0 and every sufficiently large n, an oriented graph on n vertices has
cover number at least C times the value of every fractional packing plus b n².
The same graph satisfies the integral inequality with the same b. -/
def Gap (k : ℕ) (C : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ D : Digraph (Fin n), Oriented D ∧
    (∀ P w, Fractional k D P w → C * (∑ A ∈ P, w A) + b * n^2 ≤ tau k D) ∧
    C * nu k D + b * n^2 ≤ tau k D

def threshold (k : ℕ) : ℝ :=
  (k : ℝ) / 2 / (1 - 1 / (18 * (2 * (k : ℝ) + 1)))

/-- Quantitative strengthening for any fixed length at least three. -/
theorem oriented_gap (k : ℕ) (hk : 3 ≤ k) (C : ℝ) (hc : 0 < C)
    (hlt : C < threshold k) : Gap k C := by
  sorry

/-- Refutes McDonald, Puleo and Tennenhouse, arXiv:1806.08809v2, Conjecture 1.2, p. 2. -/
theorem triangle_gap : Gap 3 (3 / 2) := by
  sorry

/-- The endpoint itself is excluded. -/
theorem triangle_range (C : ℝ) (hlt : C < 189 / 125) : Gap 3 C := by
  sorry

/-- Refutes Yuster, arXiv:2312.01901v1, Conjecture 1.5, p. 3, at every fixed k ≥ 3. -/
theorem half_gap (k : ℕ) (hk : 3 ≤ k) : Gap k ((k : ℝ) / 2) := by
  sorry

end
end YK3
