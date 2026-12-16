module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# The Recht–Ré inequality (9) for expected Gram matrices

B. Recht and C. Ré, *Toward a noncommutative arithmetic-geometric mean inequality: conjectures,
case-studies, and consequences*, COLT 2012, Proc. Mach. Learn. Res. 23 (2012) 11.1–11.24,
p. 11.6, Conjecture 1, display (9) (arXiv:1202.4184v1, p. 6, Conjecture 3.1, display (3.2)):

> Let `A₁, …, Aₙ` be a collection of positive semidefinite matrices. Then we conjecture that the
> following two inequalities always hold: […]
> `‖E_wo[∏_{j=1}^k A_{i_{k-j+1}} ∏_{j=1}^k A_{i_j}]‖ ≤ ‖E_wr[∏_{j=1}^k A_{i_{k-j+1}} ∏_{j=1}^k A_{i_j}]‖` (9)

Here `E_wo` averages over the `(n)ₖ = n!/(n-k)!` ordered tuples of distinct indices
(without replacement), `E_wr` over all `nᵏ` tuples (with replacement), and `‖·‖` is the operator
norm. Display (9) is the comparison of the expected Gram matrices `E[Pᴴ P]` of the products
`P = A_{i_k} ⋯ A_{i_1}`.

The formal definitions (`k` is written `m`).

* `Mat d`: real `d × d` matrices. `gramSum A replace m s` is the sum, over the words
  `i₁ … i_m` with letters in `s` (distinct letters when `replace = false`), of
  `A_{i₁}ᴴ ⋯ A_{i_m}ᴴ A_{i_m} ⋯ A_{i₁}`, computed by conditioning on the first letter.
* `iid A m = n⁻ᵐ · gramSum A true m univ` is the with-replacement mean `E_wr` of (9), and
  `distinct A m = ((n)ₘ)⁻¹ · gramSum A false m univ` is the without-replacement mean `E_wo`.
  For Hermitian `Aᵢ` the summand is the product in (9) with the word read backwards, a bijection
  of the index tuples in both sums.
* Norms are the Euclidean operator norm (`Matrix.Norms.L2Operator`).
* `q m n = (n)ₘ / nᵐ`, and `C m n` is the supremum of `‖distinct A m‖ / ‖iid A m‖` over all
  dimensions `d` and real positive semidefinite families `A : Fin n → Mat d` (a zero denominator
  contributes `0`; `C_nonzero` shows that excluding the zero family changes nothing for `2 ≤ m ≤ n`).

For real PSD inputs, inequality (9) for given `m ≤ n` says exactly `C m n ≤ 1`.
-/

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
variable {n d : ℕ}

/-- Sum of product Grams by conditioning on the first letter.
For suffix product P the new Gram is (P Aᵢ)ᴴ (P Aᵢ). -/
def gramSum (A : Fin n → Mat d) (replace : Bool) : ℕ → Finset (Fin n) → Mat d
  | 0, _ => 1
  | m+1, s => ∑ i ∈ s, (A i)ᴴ * gramSum A replace m
      (if replace then s else s.erase i) * A i

def iid (A : Fin n → Mat d) (m : ℕ) : Mat d :=
  ((n : ℝ)^m)⁻¹ • gramSum A true m univ

def distinct (A : Fin n → Mat d) (m : ℕ) : Mat d :=
  (n.descFactorial m : ℝ)⁻¹ • gramSum A false m univ

def q (m n : ℕ) : ℝ := (n.descFactorial m : ℝ) / (n : ℝ)^m

/-- Supremum over all finite dimensions. A zero denominator contributes zero. -/
def ratios (m n : ℕ) : Set ℝ :=
  {x | ∃ d, ∃ A : Fin n → Mat d, (∀ i, (A i).PosSemidef) ∧
    x = ‖distinct A m‖ / ‖iid A m‖}

def C (m n : ℕ) := sSup (ratios m n)

open Real

/-- Universal comparison: for `m ≤ n`, `q · ‖E_wo‖ ≤ ‖E_wr‖`, so `C ≤ 1/q`. -/
theorem universal_bound {n d m : ℕ} (A : Fin n → Mat d) (hn : m ≤ n) :
    q m n * ‖distinct A m‖ ≤ ‖iid A m‖ := by
  sorry

/-- For `2 ≤ m ≤ n`: `1 ≤ C` and `q · C ≤ 1`. -/
theorem C_range {n m : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    1 ≤ C m n ∧ q m n * C m n ≤ 1 := by
  sorry

/-- **Inequality (9) fails** for `n = k = 6`: six real positive semidefinite `16 × 16` matrices
whose without-replacement mean has operator norm more than `1.00008` times the (positive)
with-replacement norm. -/
theorem conjecture9_counterexample :
    ∃ X : Fin 6 → Mat 16, (∀ i, (X i).PosSemidef) ∧
      0 < ‖iid X 6‖ ∧ 1000080 * ‖iid X 6‖ < 1000000 * ‖distinct X 6‖ := by
  sorry

/-- The supremum exceeds one at `m = n = 6`. -/
theorem C_six_six : 1 + (80 : ℝ)/1000000 < C 6 6 := by
  sorry

/-- Excluding the zero input family leaves the same supremum. -/
theorem C_nonzero {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    C m n = sSup {x : ℝ | ∃ d, ∃ X : Fin n → Mat d, X ≠ 0 ∧
      (∀ i, (X i).PosSemidef) ∧ x = ‖distinct X m‖ / ‖iid X m‖} := by
  sorry

/-- The two rates hold simultaneously with one absolute constant `K`, for all `2 ≤ m ≤ n`:
`0 ≤ 1 - (C-1)/(1/q-1) ≤ K (n^{-1/2} + m/n)` and
`0 ≤ -log (q C) ≤ K min (n^{1/3}, √(n/(n-m+1)))`. -/
theorem sharp_rates : ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    (0 ≤ 1 - (C m n - 1) / (1/q m n - 1) ∧
      1 - (C m n - 1) / (1/q m n - 1) ≤ K * ((√n)⁻¹ + (m:ℝ)/n)) ∧
    (0 ≤ -log (q m n * C m n) ∧ -log (q m n * C m n) ≤
      K * min ((n:ℝ)^(1/3 : ℝ)) (√((n:ℝ)/(n-m+1 : ℕ)))) := by
  sorry

end Gram
