module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The sharp constant in Bourin's inequality for monotone pairs and normal matrices

J.-C. Bourin, *A journey into matrix analysis*, arXiv:2307.03064, Conjecture A (printed p. 14):
for a monotone pair of positive semidefinite matrices `A, B` and a normal matrix `Z`,
`‖A Z B‖ ≤ √2 ‖Z A B‖` for every symmetric (unitarily invariant) norm.

The statements below give the constant `2` for every Ky Fan `k`-norm and every symmetric gauge of
the singular values, and `√3` for the trace norm. For each fixed `k ≥ 1`, `2` is the least constant
valid in all dimensions for the Ky Fan `k`-norm, already for Hermitian `Z`.

The definitions.

* `Mat n`: complex `n × n` matrices. `D a`: the diagonal matrix with real entries `a`.
* `MonotonePair A B`: a unitary `Q` and nonnegative nondecreasing `a, b` with
  `A = Q D(a) Qᴴ` and `B = Q D(b) Qᴴ` (a simultaneous orthonormal eigenbasis with both
  eigenvalue lists in the same order).
* `singular A`: the square roots of the eigenvalues of `AᴴA`, listed in eigenbasis order
  (not sorted; every statement below is invariant under reordering).
* `ky k A`: the supremum of `Re tr (Rᴴ A S)` over contractions `R, S` (`Frame`) with squared
  Frobenius norm at most `k`; `ky_formula` shows it is the largest sum of at most `k` singular
  values, the Ky Fan `k`-norm.
* `Gauge N`: a symmetric gauge (seminorms allowed): nonnegative, positively homogeneous,
  subadditive, and invariant under permutations and signs.
-/

noncomputable section
namespace Bourin
open Matrix Complex
open scoped ComplexConjugate Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

def D (a : Fin n → ℝ) : Mat n := diagonal (fun i => (a i : ℂ))

def mass (M : Mat n) (j : Fin n) : ℝ := ∑ i, normSq (M i j)
def total (M : Mat n) := ∑ j, mass M j

def Frame (U : Mat n) : Prop := ∀ M : Mat n, ∀ j, mass (Uᴴ * M) j ≤ mass M j

def test (R S A : Mat n) : ℝ := ∑ l, ((Rᴴ * A * S) l l).re

def scores (k : ℕ) (A : Mat n) : Set ℝ :=
  {y | ∃ R S, Frame R ∧ Frame S ∧ total R ≤ k ∧ total S ≤ k ∧ y = test R S A}

/-- Variational Ky Fan norm, with the singular-value formula `ky_formula`. -/
def ky (k : ℕ) (A : Mat n) := sSup (scores k A)

/-- The singular values indexed by the eigenbasis of the right Gram matrix. -/
def singular (A : Mat n) (i : Fin n) :=
  Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i)

open Finset in
theorem ky_formula (A : Mat n) (k : ℕ) :
    IsGreatest {y | ∃ I : Finset (Fin n), I.card ≤ k ∧ y = ∑ i ∈ I, singular A i} (ky k A) := by
  sorry

theorem ky_trace (A : Mat n) : ky n A = ∑ i, singular A i := by
  sorry

/-- A simultaneous orthonormal eigenbasis with both lists increasing. -/
def MonotonePair (A B : Mat n) : Prop :=
  ∃ (Q : Mat n) (a b : Fin n → ℝ), Qᴴ*Q = 1 ∧ Q*Qᴴ = 1 ∧
    Monotone a ∧ Monotone b ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
    A = Q*D a*Qᴴ ∧ B = Q*D b*Qᴴ

/-- Factor `2` in every Ky Fan norm and `√3` in the trace norm. -/
theorem bourin {A B Z : Mat n} (pair : MonotonePair A B) (normal : Z * Zᴴ = Zᴴ * Z) :
    (∀ k, ky k (A*Z*B) ≤ 2 * ky k (Z*(A*B))) ∧
    ky n (A*Z*B) ≤ Real.sqrt 3 * ky n (Z*(A*B)) := by
  sorry

/-- Symmetric gauges on the list of singular values. Definiteness is
unnecessary, so symmetric seminorms are included. -/
structure Gauge (N : (Fin n → ℝ) → ℝ) : Prop where
  nn : ∀ x, 0 ≤ N x
  hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x
  add : ∀ x y, N (x+y) ≤ N x + N y
  perm : ∀ x (σ : Equiv.Perm (Fin n)), N (x ∘ σ) = N x
  signs : ∀ x y, (∀ i, |x i| = |y i|) → N x = N y

/-- Factor `2` in every symmetric gauge of the singular values. -/
theorem symmetric {A B Z : Mat n} (pair : MonotonePair A B) (normal : Z * Zᴴ = Zᴴ * Z)
    {N : (Fin n → ℝ) → ℝ} (g : Gauge N) :
    N (singular (A*Z*B)) ≤ 2 * N (singular (Z*(A*B))) := by
  sorry

/-- No smaller universal constant works, even for one fixed positive
Ky Fan index and Hermitian middle factors. -/
theorem sharp_hermitian (k : ℕ) (hk : 0 < k) (C : ℝ)
    (bound : ∀ n : ℕ, ∀ A B Z : Mat n, MonotonePair A B → Zᴴ = Z →
      ky k (A*Z*B) ≤ C * ky k (Z*(A*B))) : 2 ≤ C := by
  sorry

/-- The optimal constant over all dimensions, for each fixed positive k. -/
theorem optimal (k : ℕ) (hk : 0 < k) :
    IsLeast {C : ℝ | ∀ n : ℕ, ∀ A B Z : Mat n, MonotonePair A B → Z * Zᴴ = Zᴴ * Z →
      ky k (A*Z*B) ≤ C * ky k (Z*(A*B))} 2 := by
  sorry

/-- Cao, Question 6.4 (v1, p. 12). The complex norm is given by its axioms.
The two unitary factors are independent. Dimension zero is included. -/
theorem cao (ν : Mat n → ℝ)
    (nn : ∀ X, 0 ≤ ν X) (definite : ∀ X, ν X = 0 ↔ X = 0)
    (triangle : ∀ X Y, ν (X + Y) ≤ ν X + ν Y)
    (hom : ∀ (c : ℂ) X, ν (c • X) = ‖c‖ * ν X)
    (inv : ∀ U V X : Mat n, Uᴴ * U = 1 → U * Uᴴ = 1 →
      Vᴴ * V = 1 → V * Vᴴ = 1 → ν (U * X * V) = ν X)
    {A B Z : Mat n} (pair : MonotonePair A B) (normal : Z * Zᴴ = Zᴴ * Z) :
    ν (A * Z * B) ≤ 2 * ν (Z * (A * B)) := by
  sorry

end Bourin
