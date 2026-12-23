module

public import AbelianSquares.Main
public import AbelianSquares.Sanity
public import AbelianSquares.Exponent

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

open Filter Asymptotics Real

/-! ### Checks of the definitions -/

/-- The value `SQ n σ` is a maximum: it is attained, and it bounds every word. -/
theorem SQ_isGreatest (n : ℕ) {σ : ℕ} (hσ : 1 ≤ σ) :
    IsGreatest {k | ∃ w : List (Fin σ), w.length = n ∧ numSquares w = k} (SQ n σ) := by
  obtain ⟨w, hw, e⟩ := SQ_attained n hσ
  refine ⟨⟨w, hw, e⟩, ?_⟩
  rintro _ ⟨w', rfl, rfl⟩
  exact le_SQ w'

/-- Example 1.2 of arXiv:1604.02238: the Fibonacci word 0100101001001 contains 5 nonequivalent
abelian squares. -/
theorem fibonacci_example :
    numSquares ([0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1] : List (Fin 2)) = 5 := fibonacci_example'

/-- Values for short binary words. (The source has no table.) -/
theorem SQ_two_values : SQ 0 2 = 0 ∧ SQ 1 2 = 0 ∧ SQ 2 2 = 1 ∧ SQ 3 2 = 1 ∧ SQ 4 2 = 2 ∧
    SQ 5 2 = 3 ∧ SQ 6 2 = 4 ∧ SQ 7 2 = 4 ∧ SQ 8 2 = 6 := SQ_two_values'

/-- Values for short ternary words. -/
theorem SQ_three_values : SQ 4 3 = 2 ∧ SQ 5 3 = 3 := SQ_three_values'

/-! ### The lower bounds -/

/-- Explicit lengths: some binary word of length `4 · 3^m · (6 · 3^m)^(j+1)` contains at least
`6^(m j)` nonequivalent abelian squares. -/
theorem explicit_lower_bound (m j : ℕ) (hj : 1 ≤ j) :
    ∃ w : List (Fin 2), w.length = 4 * 3 ^ m * (6 * 3 ^ m) ^ (j + 1) ∧
      6 ^ (m * j) ≤ numSquares w := by
  obtain ⟨w, hw, e⟩ := SQ_attained (4 * 3 ^ m * (6 * 3 ^ m) ^ (j + 1)) (by norm_num : 1 ≤ 2)
  exact ⟨w, hw, by rw [e]; exact explicit_bound m j hj⟩

/-- **Main theorem.** For every alphabet with at least two letters and every `s < log 6 / log 3`
(about 1.63), `SQ′_Abel(n, σ) ≥ n ^ s` for all large `n`. -/
theorem lower_bound {σ : ℕ} (hσ : 2 ≤ σ) {s : ℝ} (hs : s < log 6 / log 3) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ SQ n σ := eventually_SQ hσ hs

/-- The same with a constant that does not depend on `σ`, for all `n ≥ 2`. (A word of length 1
contains no square.) -/
theorem lower_bound_const {s : ℝ} (hs : s < log 6 / log 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ n : ℕ, 2 ≤ σ → 2 ≤ n → c * (n : ℝ) ^ s ≤ SQ n σ := exists_const hs

/-- An exponent above `3 / 2`: `SQ′_Abel(n, σ) ≥ c n ^ (8/5)`. -/
theorem lower_bound_eight_fifths :
    ∃ c : ℝ, 0 < c ∧ ∀ σ n : ℕ, 2 ≤ σ → 2 ≤ n → c * (n : ℝ) ^ (8 / 5 : ℝ) ≤ SQ n σ := exists_const eight_fifths_lt

/-! ### The refutation -/

/-- For each single `σ ≥ 2`, `SQ′_Abel(n, σ)` is not `O(n^(3/2))`. -/
theorem not_isBigO {σ : ℕ} (hσ : 2 ≤ σ) :
    ¬ (fun n : ℕ => (SQ n σ : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) := not_isBigO' hσ

/-- For each single `σ ≥ 2`, `SQ′_Abel(n, σ)` is not `Θ(n^(3/2))`. -/
theorem not_isTheta {σ : ℕ} (hσ : 2 ≤ σ) :
    ¬ (fun n : ℕ => (SQ n σ : ℝ)) =Θ[atTop] fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) := fun h => not_isBigO' hσ h.isBigO

/-- The abelian clause of Hypothesis 7.1 is false. -/
theorem abelianClause_false : ¬ AbelianClause := abelianClause_false'

/-- The abelian clause of Hypothesis 7.1, with constants independent of `σ`, is false. -/
theorem abelianClauseUniform_false : ¬ AbelianClauseUniform := abelianClauseUniform_false'

/-- Conjecture 28 is false over every alphabet with at least two letters. -/
theorem conjecture28_false {σ : ℕ} (hσ : 2 ≤ σ) : ¬ Conjecture28 σ := conjecture28_false' hσ

/-! ### The exponent -/

/-- `SD α` gives the same bound in every torsion-free abelian group. -/
theorem SD_torsionFree {α : ℝ} (h : SD α) {Z : Type*} [AddCommGroup Z] [Module.IsTorsionFree ℤ Z]
    [DecidableEq Z] (G : Finset (Z × Z)) (hG : Set.InjOn (fun g : Z × Z => g.1 - g.2) G) :
    (G.card : ℝ) ≤ (sumsBound G : ℝ) ^ α := h.card_le G hG

/-- In particular in every real vector space, as in the definition of Katz and Tao. -/
theorem SD_vectorSpace {α : ℝ} (h : SD α) {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [DecidableEq Z] (G : Finset (Z × Z)) (hG : Set.InjOn (fun g : Z × Z => g.1 - g.2) G) :
    (G.card : ℝ) ≤ (sumsBound G : ℝ) ^ α := by
  have := HasUniqueDiv.of_isTorsionFree ℝ Z
  exact h.card_le G hG

/-- The definition of Katz and Tao allows a constant factor. This does not change the exponent. -/
theorem ktExponent_le_of_const {α C : ℝ} (h : ∀ G : Finset (ℝ × ℝ),
    Set.InjOn (fun g : ℝ × ℝ => g.1 - g.2) G → (G.card : ℝ) ≤ C * (sumsBound G : ℝ) ^ α) :
    ktExponent ≤ α := ktExponent_le_of_const' h

/-- The elementary bounds for the exponent. -/
theorem ktExponent_bounds : log 6 / log 3 ≤ ktExponent ∧ ktExponent ≤ 2 := ⟨le_ktExponent, ktExponent_le_two⟩

/-- Theorem 3.3 of arXiv:1604.02238 for every admissible exponent `α` in place of `11/6`. -/
theorem upper_bound {α : ℝ} (h : SD α) {σ : ℕ} (hσ : 1 ≤ σ) (n : ℕ) :
    (SQ n σ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ α := SQ_le h hσ

/-- Every exponent below the Katz–Tao exponent is a lower bound for all large `n`. -/
theorem lower_bound_ktExponent {σ : ℕ} (hσ : 2 ≤ σ) {s : ℝ} (hs : s < ktExponent) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ SQ n σ := eventually_of_lt_ktExponent hσ hs

/-- **The exponent.** For every alphabet with at least two letters,
`log SQ′_Abel(n, σ) / log n` tends to the Katz–Tao exponent. -/
theorem exponent_eq_ktExponent {σ : ℕ} (hσ : 2 ≤ σ) :
    Tendsto (fun n : ℕ => log (SQ n σ) / log n) atTop (nhds ktExponent) := tendsto_exponent hσ

end AbelianSquares
