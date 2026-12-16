module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# The weighted Freewan–Hayajneh inequality

For nonempty finite families `Aᵢ`, `Bᵢ` of positive definite complex matrices of one size, put
`A = ∑ Aᵢ`, `B = ∑ Bᵢ` and let `Aᵢˢ #ₜ Bᵢˢ` be the weighted geometric mean
`X #ₜ Y = X^(1/2) (X^(-1/2) Y X^(-1/2))^t X^(1/2)`. For `0 ≤ t ≤ 1`, `s ≥ 1`, `r ≥ 1`,
`p > 0` and every unitarily invariant norm,

  `‖∑ (Aᵢˢ #ₜ Bᵢˢ)^r‖ ≤ ‖(A^((1-t)srp/2) B^(tsrp) A^((1-t)srp/2))^(1/p)‖`.

The unweighted case is `t = 1/2`.

The formal definitions.

* `Sq n`: complex square matrices indexed by the finite type `n`.
* `power X x`: the real power `X^x` by the spectral theorem (`U diag(λᵢ^x) Uᴴ` for a
  Hermitian `X` with eigenvalues `λᵢ` and unitary eigenvector matrix `U`); it is applied
  only to positive definite matrices.
* `geometric A B s t`: `A^(s/2) (A^(-s/2) B^s A^(-s/2))^t A^(s/2)`, that is `Aˢ #ₜ Bˢ`.
* `lhs A B s t r`: `∑ᵢ (Aᵢˢ #ₜ Bᵢˢ)^r`; `rhs A B s t r p`: the matrix inside the norm on the
  right.
* `desc d`: the values of `d : n → ℝ` in decreasing order, as a sequence padded with zeros;
  `pref k x = x 0 + ⋯ + x (k-1)`.
* `eigenSum k X`: the sum of the `k` largest eigenvalues of a Hermitian `X` (with zero
  padding beyond the dimension).
* `singular X`: the decreasing singular values of `X` (square roots of the eigenvalues of
  `Xᴴ X`), zero padded; `kyFanNorm k X`: the Ky Fan `k`-norm, the sum of the `k` largest
  singular values.
* A unitarily invariant (semi)norm is a `Seminorm ℂ (Sq n)` unchanged under multiplication
  by unitary matrices on the left and on the right.
-/

noncomputable section
namespace FH
open Matrix Finset
open scoped Matrix ComplexOrder

abbrev Sq (n : Type) := Matrix n n ℂ

def pref (k : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range k, x i

section Order
variable {n : Type} [Fintype n] (d : n → ℝ) {k : ℕ}

def order : Fin (Fintype.card n) ≃ n :=
  let e := (Fintype.equivFin n).symm
  Fin.revPerm.trans ((Tuple.sort (d ∘ e)).trans e)

def seq (f : n → ℝ) (i : ℕ) : ℝ :=
  if h : i < Fintype.card n then f (order d ⟨i,h⟩) else 0

def desc := seq d d
end Order

section Singular
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Decreasing singular values, from the ordered Gram eigenvalues. -/
def singular (X : Sq n) (i : ℕ) :=
  Real.sqrt (desc (isHermitian_conjTranspose_mul_self X).eigenvalues i)

def kyFanNorm (k : ℕ) (X : Sq n) := pref (min k (Fintype.card n)) (singular X)
end Singular

variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Spectral real powers, used only on positive definite arguments. -/
def power (X : Sq n) (x : ℝ) : Sq n := by
  classical
  exact if h : X.IsHermitian then
    (h.eigenvectorUnitary : Sq n) * diagonal (fun i => ((h.eigenvalues i ^ x : ℝ) : ℂ)) *
      (h.eigenvectorUnitary : Sq n)ᴴ
  else 0

/-- Sum of the k greatest eigenvalues, equal to the Ky Fan k-norm on the
positive cone. The descending list is zero padded. -/
def eigenSum (k : ℕ) (X : Sq n) : ℝ := by
  classical
  exact if h : X.IsHermitian then pref k (desc h.eigenvalues) else 0

/-- The weighted geometric mean A^s #_t B^s, expanded before taking the r-th power. -/
def geometric (A B : Sq n) (s t : ℝ) :=
  power A (s/2) *
    power (power A (-(s/2)) * power B s * power A (-(s/2))) t *
    power A (s/2)

variable (A B : ι → Sq n) (s t r p : ℝ)

def lhs := ∑ i, power (geometric (A i) (B i) s t) r

def rhs :=
  let L := power (∑ i, A i) ((1-t)*(s*r*p)/2)
  power (L * power (∑ i, B i) (t*(s*r*p)) * L) (1/p)

variable {s t r p}
variable (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef)
    (hs : 1 ≤ s) (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : 1 ≤ r) (hp : 0 < p)
include hA hB hs ht hr hp

/-- Simultaneous Ky Fan inequalities, including both endpoint weights. -/
theorem freewanHayajneh_eigenSum (k : ℕ) (hk : k ≤ Fintype.card n) :
    eigenSum k (lhs A B s t r) ≤ eigenSum k (rhs A B s t r p) := by
  sorry

/-- The singular-value formulation, with zero padding beyond the dimension. -/
theorem freewanHayajneh_kyFan (k : ℕ) :
    kyFanNorm k (lhs A B s t r) ≤ kyFanNorm k (rhs A B s t r p) := by
  sorry

/-- Weighted Freewan–Hayajneh for every two-sided unitarily invariant norm.
Definiteness of the norm is unnecessary. -/
theorem freewanHayajneh [Nonempty n] (N : Seminorm ℂ (Sq n))
    (hN : ∀ U V : unitaryGroup n ℂ, ∀ X : Sq n, N (U.val * X * V.val) = N X) :
    N (lhs A B s t r) ≤ N (rhs A B s t r p) := by
  sorry

end FH
