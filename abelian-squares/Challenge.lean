module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Module.Torsion.Free

@[expose] public section

/-!
# Nonequivalent abelian squares

T. Kociumaka, J. Radoszewski, W. Rytter, T. Waleń, *Maximum number of distinct and nonequivalent
nonstandard squares in a word*, arXiv:1604.02238, define `SQ′_Abel(n, σ)` as "the maximum number of
Abelian [...] squares in a word of length n over an alphabet of size σ which are nonequivalent in
the Abelian [...] sense" (section 1). Two words are equivalent in the abelian sense when they have
the same Parikh vector.

Section 7: "Hypothesis 7.1. For every σ ≥ 2, SQ′_Abel(n, σ) = Θ(n^(3/2)), SQ′_op(n, σ) = Θ(n), and
SQ′_param(n, σ) = Θ(n) (with constant factors independent of σ)."

Only the first clause is treated here. It is false for every `σ ≥ 2`. (The third clause, on
parameterized squares with constants independent of σ, was refuted by Hamai et al.,
arXiv:2408.04920v2, Theorem 2. The second, on order-preserving squares, is not treated.)

G. Fici, F. Mignosi, J. Shallit, *Abelian-square-rich words*, arXiv:1701.00948: "Conjecture 28.
Every word of length n contains at most Θ(n√n) inequivalent abelian squares."

The last section identifies the exponent of `SQ′_Abel(n, σ)` with the exponent for sums and
differences of N. Katz and T. Tao, *New bounds for Kakeya problems*, arXiv:math/0102135,
Definition 3.1. The upper bound is the argument of Kociumaka et al., Theorem 3.3.
-/

namespace AbelianSquares

/-- The Parikh vector of a word: how often each letter occurs. -/
def parikh {σ : ℕ} (w : List (Fin σ)) : Fin σ → ℕ := fun a => w.count a

/-- `P` is the Parikh vector of the half of an abelian square occurring in `w`: some factor `u ++ v`
of `w` has nonempty halves with the same Parikh vector `P`. -/
def IsSquareVector {σ : ℕ} (w : List (Fin σ)) (P : Fin σ → ℕ) : Prop :=
  ∃ u v : List (Fin σ), u ≠ [] ∧ v ≠ [] ∧ u ++ v <:+: w ∧ parikh u = P ∧ parikh v = P

/-- The number of nonequivalent abelian squares in `w`. Two abelian squares are equivalent when
their halves have the same Parikh vector. -/
noncomputable def numSquares {σ : ℕ} (w : List (Fin σ)) : ℕ := {P | IsSquareVector w P}.ncard

/-- `SQ′_Abel(n, σ)`: the maximum of `numSquares w` over all words `w` of length `n` over an
alphabet with `σ` letters. -/
noncomputable def SQ (n σ : ℕ) : ℕ :=
  sSup {k | ∃ w : List (Fin σ), w.length = n ∧ numSquares w = k}

open Filter Asymptotics Real

/-- The abelian clause of Hypothesis 7.1, with constants that may depend on `σ`. -/
def AbelianClause : Prop :=
  ∀ σ : ℕ, 2 ≤ σ → (fun n : ℕ => (SQ n σ : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)

/-- The abelian clause of Hypothesis 7.1 as printed, with constants independent of `σ`. -/
def AbelianClauseUniform : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ σ : ℕ, 2 ≤ σ → ∀ n : ℕ, n₀ ≤ n →
    c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ SQ n σ ∧ (SQ n σ : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)

/-- Conjecture 28 of arXiv:1701.00948 for one alphabet of size `σ`: every word of length `n`
contains at most `O(n√n)` inequivalent abelian squares. -/
def Conjecture28 (σ : ℕ) : Prop :=
  ∃ C : ℝ, ∃ n₀ : ℕ, ∀ w : List (Fin σ), n₀ ≤ w.length →
    (numSquares w : ℝ) ≤ C * (w.length * √(w.length : ℝ))

/-- The largest of the numbers of values of `a`, of `b` and of `a + b` on `G`. -/
def sumsBound {Z : Type*} [DecidableEq Z] [Add Z] (G : Finset (Z × Z)) : ℕ :=
  max (max (G.image Prod.fst).card (G.image Prod.snd).card) (G.image fun g => g.1 + g.2).card

/-- `SD α` is the statement `SD({0, 1, ∞}, α)` over the real line: `#G ≤ N ^ α` for every finite
`G ⊆ ℝ × ℝ` on which `(a, b) ↦ a - b` is one-to-one, where `N` is the largest of the numbers of
values of `a`, of `b` and of `a + b` on `G`. -/
noncomputable def SD (α : ℝ) : Prop :=
  ∀ G : Finset (ℝ × ℝ), Set.InjOn (fun g : ℝ × ℝ => g.1 - g.2) G →
    (G.card : ℝ) ≤ (sumsBound G : ℝ) ^ α

/-- The Katz–Tao exponent for sums and differences: the infimum of all `α` with `SD α`. -/
noncomputable def ktExponent : ℝ := sInf {α | SD α}

/-! ### Checks of the definitions -/

/-- The value `SQ n σ` is a maximum: it is attained, and it bounds every word. -/
theorem SQ_isGreatest (n : ℕ) {σ : ℕ} (hσ : 1 ≤ σ) :
    IsGreatest {k | ∃ w : List (Fin σ), w.length = n ∧ numSquares w = k} (SQ n σ) := by sorry

/-- Example 1.2 of arXiv:1604.02238: the Fibonacci word 0100101001001 contains 5 nonequivalent
abelian squares. -/
theorem fibonacci_example :
    numSquares ([0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] : List (Fin 2)) = 5 := by sorry

/-- Values for short binary words. (The source has no table.) -/
theorem SQ_two_values : SQ 0 2 = 0 ∧ SQ 1 2 = 0 ∧ SQ 2 2 = 1 ∧ SQ 3 2 = 1 ∧ SQ 4 2 = 2 ∧
    SQ 5 2 = 3 ∧ SQ 6 2 = 4 ∧ SQ 7 2 = 4 ∧ SQ 8 2 = 6 := by sorry

/-- Values for short ternary words. -/
theorem SQ_three_values : SQ 4 3 = 2 ∧ SQ 5 3 = 3 := by sorry

/-! ### The lower bounds -/

/-- Explicit lengths: some binary word of length `4 · 3^m · (6 · 3^m)^(j+1)` contains at least
`6^(m j)` nonequivalent abelian squares. -/
theorem explicit_lower_bound (m j : ℕ) (hj : 1 ≤ j) :
    ∃ w : List (Fin 2), w.length = 4 * 3 ^ m * (6 * 3 ^ m) ^ (j + 1) ∧
      6 ^ (m * j) ≤ numSquares w := by sorry

/-- **Main theorem.** For every alphabet with at least two letters and every `s < log 6 / log 3`
(about 1.63), `SQ′_Abel(n, σ) ≥ n ^ s` for all large `n`. -/
theorem lower_bound {σ : ℕ} (hσ : 2 ≤ σ) {s : ℝ} (hs : s < log 6 / log 3) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ SQ n σ := by sorry

/-- The same with a constant that does not depend on `σ`, for all `n ≥ 2`. (A word of length 1
contains no square.) -/
theorem lower_bound_const {s : ℝ} (hs : s < log 6 / log 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ n : ℕ, 2 ≤ σ → 2 ≤ n → c * (n : ℝ) ^ s ≤ SQ n σ := by sorry

/-- An exponent above `3 / 2`: `SQ′_Abel(n, σ) ≥ c n ^ (8/5)`. -/
theorem lower_bound_eight_fifths :
    ∃ c : ℝ, 0 < c ∧ ∀ σ n : ℕ, 2 ≤ σ → 2 ≤ n → c * (n : ℝ) ^ (8 / 5 : ℝ) ≤ SQ n σ := by sorry

/-! ### The refutation -/

/-- For each single `σ ≥ 2`, `SQ′_Abel(n, σ)` is not `O(n^(3/2))`. -/
theorem not_isBigO {σ : ℕ} (hσ : 2 ≤ σ) :
    ¬ (fun n : ℕ => (SQ n σ : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) := by sorry

/-- For each single `σ ≥ 2`, `SQ′_Abel(n, σ)` is not `Θ(n^(3/2))`. -/
theorem not_isTheta {σ : ℕ} (hσ : 2 ≤ σ) :
    ¬ (fun n : ℕ => (SQ n σ : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) := by sorry

/-- The abelian clause of Hypothesis 7.1 is false. -/
theorem abelianClause_false : ¬ AbelianClause := by sorry

/-- The abelian clause of Hypothesis 7.1, with constants independent of `σ`, is false. -/
theorem abelianClauseUniform_false : ¬ AbelianClauseUniform := by sorry

/-- Conjecture 28 is false over every alphabet with at least two letters. -/
theorem conjecture28_false {σ : ℕ} (hσ : 2 ≤ σ) : ¬ Conjecture28 σ := by sorry

/-! ### The exponent -/

/-- `SD α` gives the same bound in every torsion-free abelian group. -/
theorem SD_torsionFree {α : ℝ} (h : SD α) {Z : Type*} [AddCommGroup Z] [Module.IsTorsionFree ℤ Z]
    [DecidableEq Z] (G : Finset (Z × Z)) (hG : Set.InjOn (fun g : Z × Z => g.1 - g.2) G) :
    (G.card : ℝ) ≤ (sumsBound G : ℝ) ^ α := by sorry

/-- In particular in every real vector space, as in the definition of Katz and Tao. -/
theorem SD_vectorSpace {α : ℝ} (h : SD α) {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [DecidableEq Z] (G : Finset (Z × Z)) (hG : Set.InjOn (fun g : Z × Z => g.1 - g.2) G) :
    (G.card : ℝ) ≤ (sumsBound G : ℝ) ^ α := by sorry

/-- The definition of Katz and Tao allows a constant factor. This does not change the exponent. -/
theorem ktExponent_le_of_const {α C : ℝ} (h : ∀ G : Finset (ℝ × ℝ),
    Set.InjOn (fun g : ℝ × ℝ => g.1 - g.2) G → (G.card : ℝ) ≤ C * (sumsBound G : ℝ) ^ α) :
    ktExponent ≤ α := by sorry

/-- The elementary bounds for the exponent. -/
theorem ktExponent_bounds : log 6 / log 3 ≤ ktExponent ∧ ktExponent ≤ 2 := by sorry

/-- Theorem 3.3 of arXiv:1604.02238 for every admissible exponent `α` in place of `11/6`. -/
theorem upper_bound {α : ℝ} (h : SD α) {σ : ℕ} (hσ : 1 ≤ σ) (n : ℕ) :
    (SQ n σ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ α := by sorry

/-- Every exponent below the Katz–Tao exponent is a lower bound for all large `n`. -/
theorem lower_bound_ktExponent {σ : ℕ} (hσ : 2 ≤ σ) {s : ℝ} (hs : s < ktExponent) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ SQ n σ := by sorry

/-- **The exponent.** For every alphabet with at least two letters,
`log SQ′_Abel(n, σ) / log n` tends to the Katz–Tao exponent. -/
theorem exponent_eq_ktExponent {σ : ℕ} (hσ : 2 ≤ σ) :
    Tendsto (fun n : ℕ => log (SQ n σ) / log n) atTop (nhds ktExponent) := by sorry

end AbelianSquares
