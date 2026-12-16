module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Duchi's expected operator norm comparison

J. C. Duchi, *Commentary on "Towards a Noncommutative Arithmetic-Geometric Mean Inequality"
by B. Recht and C. Ré*, JMLR W&CP 23 (COLT 2012), 11.25–11.27, p. 11.25.
Combining (2) and (3) gives the following restatement in index notation.

> for positive semidefinite `A₁, …, Aₙ` and `k ≤ n`, is
> `E_wo |||A_{i₁} ⋯ A_{i_k}||| ≤ E_wr |||A_{i₁} ⋯ A_{i_k}|||`?

Here `E_wr` averages over all `n^k` index words (independent uniform draws, with replacement)
and `E_wo` over the `n!/(n-k)!` words of distinct indices (draws without replacement), and
`|||·|||` is the operator norm. The norm is taken before averaging; Recht and Ré's conjecture
takes it after averaging.

The formal definitions.

* `Op E`: continuous linear endomorphisms of a real inner product space `E`; the statements
  take `E` finite-dimensional (any dimension). `score A l = ‖A_{l₁} ⋯ A_{l_k}‖` for a word `l`.
* `iid m f = Σ_{w ∈ [n]^m} f w` and `W m f = iid m f / n^m`: the with-replacement mean.
  `allWords` restates `iid` as the sum over all functions `Fin m → Fin n`.
* `shuffle l f = Σ_σ f (σ ∘ l)` over all permutations `σ` of the labels, and
  `D l f = shuffle l f / n!`: for a list `l` of `m` distinct labels this is the
  without-replacement mean. `distinctWords` restates it as the sum over injections
  `Fin m ↪ Fin n` divided by `n(n-1)⋯(n-m+1)`.
* `PSD A`: `A` is self-adjoint and `⟪A x, x⟫ ≥ 0`. `Proj A`: `A` is an orthogonal projection
  (self-adjoint and idempotent); `projection_iff` relates it to Mathlib's `IsStarProjection`.
* `positive m n`: `m ≤ 3`, or `m = 4` and `n ≤ 7`.
* `Space ι`: the Euclidean space `⊕_{σ ∈ Perm ι} ℝ²` (dimension `2 · |ι|!`) carrying the
  witnesses. `equalRank A`: all `A i` have the same rank. `first h`: the labels `[0,1,2,3]`.
* `F a c s = 3/t - 3 + (a(3/t + 3 + t) + c/t²)/s` with `t = √(1-s²)`; `Minimum a c M`: `M` is
  the minimum of `F a c` over `0 < s`, `s² ≤ 1/2`. With `α n = 1/(n-2)`, `γ n = 1/((n-1)(n-2))`
  and `scale n = n(n-1)(n-2)`, `coefficient n M = scale n · (n + 2 + M) / n⁴`.
* `complexScore A l`: the same operator norm for complex-linear endomorphisms of a
  finite-dimensional complex inner product space.

The results. `projection_classification`: for `0 < n` and `m ≤ n` the projection inequality
`D ≤ W` holds for every family exactly when `positive m n`. `proj_negative`: outside that range
there are equal-rank projection counterexamples with `W < D`. `psd_short`: `D ≤ W` for PSD
families through three draws. `psd_negative`: PSD contraction counterexamples whenever
`5 ≤ m ≤ n`, or `m = 4` and `5 ≤ n`. `sharp_optimum`: for `n ≥ 96`, the sharp four-draw
projection bound `coefficient n M · D ≤ W`, attained by an equal-rank example with `D > 0`.
`complex_positive`, `complex_psd_short` and `complex_sharp_lower` transfer the inequalities to
complex spaces.
-/

noncomputable section

namespace Duchi

section Sampling
open Finset Equiv

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Unnormalized independent sampling: the sum of `f` over all words of length `m`. -/
def iid : ℕ → (List ι → ℝ) → ℝ
  | 0, f => f []
  | m+1, f => ∑ i, iid m (fun l => f (i :: l))

/-- Uniform sampling without replacement by shuffling a fixed list of distinct labels. -/
def shuffle (l : List ι) (f : List ι → ℝ) := ∑ σ : Perm ι, f (l.map σ)

end Sampling

section Operators
open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

/-- The operator norm of the ordered product along the word `l`. -/
def score {ι : Type} (A : ι → Op E) (l : List ι) := ‖(l.map A).prod‖

/-- Positive semidefinite. -/
structure PSD (A : Op E) : Prop where
  sym : star A = A
  pos : ∀ x, 0 ≤ ⟪A x, x⟫

/-- Orthogonal projection. -/
structure Proj (A : Op E) : Prop where
  sym : star A = A
  idem : A * A = A

end Operators

section Blocks
open Equiv Finset ContinuousLinearMap
open scoped RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- One copy of the plane for each permutation of the labels. -/
abbrev Space (ι : Type) := PiLp 2 (fun _ : Perm ι => Plane)
variable (u : ι → Plane) (w : ι → ℝ)

def equalRank {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : ι → Op E) :=
  ∀ i j, Module.finrank ℝ (LinearMap.range (T i).toLinearMap) =
    Module.finrank ℝ (LinearMap.range (T j).toLinearMap)

end Blocks

section Four
open Equiv Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (A : ι → Op E) (a b c d : ι)

def α (n : ℝ) := 1/(n-2)
def γ (n : ℝ) := 1/((n-1)*(n-2))
def scale (n : ℝ) := n*(n-1)*(n-2)

end Four

section Reduction
open Real

def base (t : ℝ) := 3/t - 3
def U (a c t : ℝ) := a*(3/t+3+t) + c/t^2
def F (a c s : ℝ) := base √(1-s^2) + U a c √(1-s^2)/s
def arc (s : ℝ) := 0 < s ∧ s^2 ≤ 1/2
/-- `M` is the minimum of `F a c` on `0 < s, s² ≤ 1/2`, attained. -/
def Minimum (a c M : ℝ) := ∃ s, arc s ∧ F a c s = M ∧ ∀ y, arc y → M ≤ F a c y

end Reduction

section Templates
open Equiv Finset
variable {n : ℕ}

/-- The four labels `0, 1, 2, 3` of `Fin n`. -/
def first (h : 4 ≤ n) := [Fin.castLE h 0, Fin.castLE h 1, Fin.castLE h 2, Fin.castLE h 3]

end Templates

section Results
open Equiv
variable {m n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- The with-replacement mean of `f` over words of length `m`. -/
def W (m : ℕ) (f : List (Fin n) → ℝ) := iid m f / (n:ℝ)^m
/-- The mean of `f` over all relabellings of `l`; for distinct labels, the without-replacement
mean. -/
def D (l : List (Fin n)) (f : List (Fin n) → ℝ) :=
  shuffle l f / Fintype.card (Perm (Fin n))

theorem psd_short (A : Fin n → Op E) (P : ∀ i, PSD (A i))
    (l : List (Fin n)) (hl : l.Nodup) (hm : l.length ≤ 3) (hn : 0 < n) :
    D l (score A) ≤ W l.length (score A) := by
  sorry

def positive (m n : ℕ) := m ≤ 3 ∨ (m = 4 ∧ n ≤ 7)

theorem proj_negative (hm : m ≤ n) (h : ¬ positive m n) :
    ∃ (A : Fin n → Op (Space (Fin n))) (l : List (Fin n)),
      l.Nodup ∧ l.length = m ∧ (∀ i, Proj (A i)) ∧ equalRank A ∧ W m (score A) < D l (score A) := by
  sorry

theorem projection_classification (hn : 0 < n) (hm : m ≤ n) :
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (A : Fin n → Op V) (l : List (Fin n)), l.Nodup → l.length = m →
      (∀ i, Proj (A i)) → D l (score A) ≤ W m (score A)) ↔ positive m n := by
  sorry

theorem psd_negative (hm : m ≤ n) (h : 5 ≤ m ∨ m = 4 ∧ 5 ≤ n) :
    ∃ (A : Fin n → Op (Space (Fin n))) (l : List (Fin n)),
      l.Nodup ∧ l.length = m ∧ (∀ i, PSD (A i) ∧ ‖A i‖ ≤ 1) ∧ W m (score A) < D l (score A) := by
  sorry

end Results

section Optimum
open Equiv Real
variable {n : ℕ} {M : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- (n)₃ (n + 2 + M) / n⁴, where M is the minimum of F. -/
def coefficient (n : ℕ) (M : ℝ) := scale n * ((n:ℝ)+2+M) / (n:ℝ)^4

lemma four_le_of_96 (hn : 96 ≤ n) : 4 ≤ n := Nat.le_trans (by decide : 4 ≤ 96) hn

theorem sharp_optimum (hn : 96 ≤ n) :
    ∃ M, Minimum (α n) (γ n) M ∧
      (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        (A : Fin n → Op V) (l : List (Fin n)), l.Nodup → l.length = 4 →
        (∀ i, Proj (A i)) → coefficient n M * D l (score A) ≤ W 4 (score A)) ∧
      ∃ A : Fin n → Op (Space (Fin n)), (∀ i, Proj (A i)) ∧ equalRank A ∧
        0 < D (first (four_le_of_96 hn)) (score A) ∧
        W 4 (score A) = coefficient n M * D (first (four_le_of_96 hn)) (score A) := by
  sorry

end Optimum

section Complex
open ContinuousLinearMap

theorem projection_iff {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : Op V) : Proj T ↔ IsStarProjection T := by
  sorry

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
local instance realInnerProduct : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
local instance realFiniteDimensional : FiniteDimensional ℝ E := Module.Finite.trans ℂ E

/-- The operator norm of the ordered product, for complex-linear operators. -/
def complexScore (A : Fin n → E →L[ℂ] E) (l : List (Fin n)) := ‖(l.map A).prod‖

theorem complex_positive (A : Fin n → E →L[ℂ] E) (P : ∀ i, IsStarProjection (A i))
    (l : List (Fin n)) (hl : l.Nodup) (hm : positive l.length n) (hn : 0 < n) :
    D l (complexScore A) ≤ W l.length (complexScore A) := by
  sorry

theorem complex_psd_short (A : Fin n → E →L[ℂ] E)
    (S : ∀ i, IsSelfAdjoint (A i)) (P : ∀ i x, 0 ≤ RCLike.re (inner ℂ (A i x) x))
    (l : List (Fin n)) (hl : l.Nodup) (hm : l.length ≤ 3) (hn : 0 < n) :
    D l (complexScore A) ≤ W l.length (complexScore A) := by
  sorry

theorem complex_sharp_lower {M : ℝ} (hn : 96 ≤ n) (m : Minimum (α n) (γ n) M)
    (A : Fin n → E →L[ℂ] E) (P : ∀ i, IsStarProjection (A i))
    (l : List (Fin n)) (hl : l.Nodup) (h : l.length = 4) :
    coefficient n M * D l (complexScore A) ≤ W 4 (complexScore A) := by
  sorry

end Complex

section SamplingWords
open Finset Equiv
variable {n m : ℕ}

theorem allWords (m : ℕ) (f : List (Fin n) → ℝ) :
    iid m f = ∑ w : Fin m → Fin n, f (List.ofFn w) := by
  sorry

theorem distinctWords (l : List (Fin n)) (hl : l.Nodup) (h : l.length = m)
    (f : List (Fin n) → ℝ) :
    D l f = (∑ w : Fin m ↪ Fin n, f (List.ofFn w)) / (n.descFactorial m : ℝ) := by
  sorry

end SamplingWords

end Duchi
