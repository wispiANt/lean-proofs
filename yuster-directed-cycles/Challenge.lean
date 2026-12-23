module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Yuster's Conjecture 1.5 (R. Yuster, *Packing and covering a given directed graph in a directed
graph*, arXiv 2312.01901) says that for fixed `k ≥ 3` one has `τ_k(D) ≤ (k / 2) ν_k(D)` for all
digraphs `D` with sufficiently many vertices. Digraphs are loopless; 2-cycles are allowed; parallel
arcs cannot occur (`Adj` is a relation). `Solution.lean` proves that this fails for every
`k ≥ 4`. -/

namespace YusterAllK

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

/-- **Yuster's bound fails for every `k ≥ 4`.** Some finite loopless digraph `D` has
`τ_k(D) > (k / 2) ν_k(D)`. The digraphs constructed here contain 2-cycles, which the source
allows. -/
theorem fails_for_all_k (k : ℕ) (hk : 4 ≤ k) : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (D : Digraph V), (∀ v, ¬ D.Adj v v) ∧ k * nu k D < 2 * tau k D := by
  sorry

/-- **Yuster's Conjecture 1.5 is false for every `k ≥ 4`.** For every sufficiently large `n` some
loopless digraph `D` with `n` vertices has `τ_k(D) > (k / 2) ν_k(D)`. The conjecture claims the
opposite for all digraphs of every large order. The digraphs constructed here contain 2-cycles,
which the source allows. -/
theorem fails_for_large_orders (k : ℕ) (hk : 4 ≤ k) : ∃ n₀, ∀ n ≥ n₀,
    ∃ D : Digraph (Fin n), (∀ v, ¬ D.Adj v v) ∧ k * nu k D < 2 * tau k D := by
  sorry

/-- **The gap is quadratic.** For every `k ≥ 4` there is `c > 0` such that for every sufficiently
large `n` some loopless digraph `D` with `n` vertices has `2 τ_k(D) ≥ k ν_k(D) + c n²`. So
`τ_k ≤ (k / 2) ν_k + o(n²)` is false as well. The digraphs constructed here contain 2-cycles. -/
theorem quadratic_gap (k : ℕ) (hk : 4 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∃ n₀, ∀ n ≥ n₀,
    ∃ D : Digraph (Fin n), (∀ v, ¬ D.Adj v v) ∧ (k : ℝ) * nu k D + c * n ^ 2 ≤ 2 * tau k D := by
  sorry

end YusterAllK
