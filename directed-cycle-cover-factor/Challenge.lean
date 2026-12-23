module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! # Covers and fractional packings of directed `k`-cycles

R. Yuster, *Packing and covering a given directed graph in a directed graph*, arXiv 2312.01901,
proves `τ_k ≤ (2 k / 3) ν*_k` for all arc-weighted directed multigraphs (Theorem 1.2) and conjectures
that the factor can be improved (page 3). `Solution.lean` proves that the best factor `C_k` in
`τ_k ≤ C ν*_k` satisfies `C_k ≤ c* k` for every `k ≥ 2` and `C_k / k → c*`, with
`0.539 < c* ≤ 0.545`.

The random label rule adapts Kalantarzadeh, Klein and Reis, *A Randomized Rounding Approach
for DAG Edge Deletion*, arXiv:2507.07943v1, §2. Their §3 gives the Fourier obstruction for
a single law. Here the game allows mixtures and the sharpness examples are directed graphs.

## Definitions

Directed `k`-cycles in finite directed multigraphs with arc weights, the covering number `τ_k`, the
fractional packing number `ν*_k`, and the constant `c*` of the random potential game. -/

namespace YusterSharp

open Finset MeasureTheory ProbabilityTheory

/-- A directed multigraph with vertex set `V` and arc set `A`. Loops and parallel arcs are
allowed. -/
structure MultiDigraph (V A : Type) where
  /-- the tail of an arc -/
  src : A → V
  /-- the head of an arc -/
  tgt : A → V

namespace MultiDigraph

variable {V A : Type} (G : MultiDigraph V A)

/-- No loops and no parallel arcs. (2-cycles are allowed.) -/
def IsSimple : Prop := (∀ a, G.src a ≠ G.tgt a) ∧ Function.Injective fun a => (G.src a, G.tgt a)

/-- The arcs `e 0, e 1, …, e (k - 1)` form a directed `k`-cycle with `k` distinct vertices
(`finRotate k i` is `i + 1`, and `0` for the last `i`). -/
def IsDirCycle {k : ℕ} (e : Fin k → A) : Prop :=
  Function.Injective (fun i => G.src (e i)) ∧ ∀ i, G.tgt (e i) = G.src (e (finRotate k i))

/-- `U` contains an arc of every directed `k`-cycle. -/
def IsCover (k : ℕ) (U : Finset A) : Prop :=
  ∀ e : Fin k → A, G.IsDirCycle e → ∃ i, e i ∈ U

/-- `τ_k`: the least weight of a set of arcs that meets every directed `k`-cycle. -/
noncomputable def tau (k : ℕ) (w : A → ℝ) : ℝ :=
  sInf {t | ∃ U : Finset A, G.IsCover k U ∧ t = ∑ a ∈ U, w a}

/-- A fractional cover: every directed `k`-cycle has total value at least `1`. -/
def IsFracCover (k : ℕ) (x : A → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧ ∀ e : Fin k → A, G.IsDirCycle e → 1 ≤ ∑ i, x (e i)

/-- A fractional packing: a nonnegative function on arc sets that vanishes on every set that is not
the arc set of a directed `k`-cycle, such that the cycles through an arc `a` have total value at
most `w a`. -/
def IsFracPacking [Fintype A] [DecidableEq A] (k : ℕ) (w : A → ℝ) (y : Finset A → ℝ) : Prop :=
  (∀ C, 0 ≤ y C) ∧ (∀ C, y C ≠ 0 → ∃ e : Fin k → A, G.IsDirCycle e ∧ C = univ.image e) ∧
    ∀ a, ∑ C with a ∈ C, y C ≤ w a

/-- `ν*_k`: the largest total value of a fractional packing of directed `k`-cycles. -/
noncomputable def nuStar [Fintype A] [DecidableEq A] (k : ℕ) (w : A → ℝ) : ℝ :=
  sSup {t | ∃ y, G.IsFracPacking k w y ∧ t = ∑ C, y C}

end MultiDigraph

/-- `c` is admissible if some random law `μ` on `[0, 1)` satisfies `P(φ' - φ ≤ e) ≤ c (1 + e)` for
all `e ≥ -1`, where `φ, φ'` are two independent samples from `μ`. The random law is `κ ω`, with `ω`
drawn from the probability space `(Ω, P)`. -/
def Admissible (c : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (κ : Kernel Ω ℝ) (_ : IsMarkovKernel κ), (∀ ω, κ ω (Set.Ico 0 1) = 1) ∧
    ∀ e : ℝ, -1 ≤ e → ∫⁻ ω, ((κ ω).prod (κ ω)) {z | z.2 - z.1 ≤ e} ∂P ≤ ENNReal.ofReal (c * (1 + e))

/-- The constant `c*`. -/
noncomputable def cStar : ℝ := sInf {c | Admissible c}

/-- The best constant `C_k` in `τ_k ≤ C ν*_k` for finite simple digraphs. -/
noncomputable def bestFactor (k : ℕ) : ℝ :=
  sInf {C | 0 ≤ C ∧ ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq A] (G : MultiDigraph V A),
    G.IsSimple → G.tau k (fun _ => 1) ≤ C * G.nuStar k fun _ => 1}

/-- The infimum in `tau` and the supremum in `nuStar` are attained. -/
theorem optima_attained {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    (∃ U, G.IsCover k U ∧ ∑ a ∈ U, w a = G.tau k w) ∧
      ∃ y, G.IsFracPacking k w y ∧ ∑ C, y C = G.nuStar k w := by
  sorry

/-- **Upper bound.** `τ_k ≤ c* k ν*_k` for every finite directed multigraph with arc weights. -/
theorem upper_bound {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ cStar * k * G.nuStar k w := by
  sorry

/-- The rounding form: every fractional cover yields a cover. -/
theorem cover_of_fracCover {V A : Type} [Fintype V] [Fintype A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) {x : A → ℝ} (hx : G.IsFracCover k x) :
    ∃ U, G.IsCover k U ∧ ∑ a ∈ U, w a ≤ cStar * k * ∑ a, w a * x a := by
  sorry

/-- `τ_k ≤ 0.545 k ν*_k`. -/
theorem upper_bound_545 {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ 0.545 * k * G.nuStar k w := by
  sorry

/-- `τ_k ≤ (2 - √2) k ν*_k`. -/
theorem upper_bound_sqrt {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] (G : MultiDigraph V A)
    {k : ℕ} (hk : 2 ≤ k) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    G.tau k w ≤ (2 - √2) * k * G.nuStar k w := by
  sorry

/-- `τ_3 ≤ 1.635 ν*_3`. -/
theorem upper_bound_three {V A : Type} [Fintype V] [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) {w : A → ℝ} (hw : ∀ a, 0 ≤ w a) :
    G.tau 3 w ≤ 1.635 * G.nuStar 3 w := by
  sorry

/-- **Bounds for `c*`.** -/
theorem cStar_bounds : 0.539 < cStar ∧ cStar ≤ 0.545 := by
  sorry

/-- `C_k ≤ c* k`. -/
theorem bestFactor_le_cStar {k : ℕ} (hk : 2 ≤ k) : bestFactor k ≤ cStar * k := by
  sorry

/-- **Sharpness.** For every `c < c*` and every large `k`, some finite simple digraph without
2-cycles has `τ_k > c k ν*_k`. -/
theorem lower_bound {c : ℝ} (hc : c < cStar) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ (V A : Type) (_ : Fintype V) (_ : Fintype A) (_ : DecidableEq A) (G : MultiDigraph V A),
      G.IsSimple ∧ (∀ a b, ¬ (G.src a = G.tgt b ∧ G.tgt a = G.src b)) ∧
        c * k * G.nuStar k (fun _ => 1) < G.tau k fun _ => 1 := by
  sorry

/-- **The constant.** `C_k / k → c*`. -/
theorem bestFactor_limit :
    Filter.Tendsto (fun k : ℕ => bestFactor k / k) Filter.atTop (nhds cStar) := by
  sorry

end YusterSharp
