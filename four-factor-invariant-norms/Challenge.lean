module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.Cone.Extension

@[expose] public section
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
abbrev Mat (n K : Type*) := Matrix n n K
variable {M : Mat n K}
lemma herm (h : 0 ≤ M) : Mᴴ = M := h.posSemidef.isHermitian
end Zhang

open Zhang
noncomputable section
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {X : Mat d K}

namespace Recht
def S (A : Fin n → Mat d K) := ∑ i, A i

/-- Ordered products with four distinct indices, grouped by the two inner indices. -/
def F₄ (A : Fin n → Mat d K) :=
  ∑ j, ∑ k, ∑ i, ∑ l,
    if k ≠ j ∧ i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ l ≠ i then
      A i * A j * A k * A l else 0

def rate (n : ℕ) : ℝ := ((n:ℝ)-1)*(n-2 : ℝ)*(n-3 : ℝ)/(n:ℝ)^3

-- The solution defines count in a separate module. Name its numeral
-- proofs explicitly so they remain distinct from those generated for rate.
lemma count._proof_1 : Nat.AtLeastTwo (1 + 1) := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
lemma count._proof_2 : Nat.AtLeastTwo (2 + 1) := @Nat.instAtLeastTwoHAddOfNat 2 (@Nat.instNeZeroSucc 1)

/-- The number of ordered quadruples of distinct indices. -/
def count (n : ℕ) : ℝ :=
  (n:ℝ)*(n-1 : ℝ)*
    (n - @OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ count._proof_1) : ℝ)*
    (n - @OfNat.ofNat ℝ (nat_lit 3) (@instOfNatAtLeastTwo ℝ (nat_lit 3) _ count._proof_2) : ℝ)

def withoutReplacement (A : Fin n → Mat d K) := (count n)⁻¹ • F₄ A
def withReplacement (A : Fin n → Mat d K) := ((1/(n:ℝ)) • S A)^4

lemma Spos (h : ∀ i, 0 ≤ A i) : 0 ≤ S A :=
  sum_nonneg fun i _ => h i

lemma sHerm (h : ∀ i, 0 ≤ A i) : (S A)ᴴ = S A := herm (Spos h)

end Recht
end

noncomputable section
namespace Recht.Two
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X : Mat d K}
def tr (X : Mat d K) : ℝ := RCLike.re X.trace

structure Proj (P : Mat d K) : Prop where
  adj : Pᴴ = P
  sq : P * P = P

def avg (n : ℕ) := (n : ℝ)⁻¹

def pref (k : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range k, x i
section
variable {dim : Type*} [Fintype dim] (d : dim → ℝ)
def order : Fin (Fintype.card dim) ≃ dim :=
  let e := (Fintype.equivFin dim).symm
  Fin.revPerm.trans ((Tuple.sort (d ∘ e)).trans e)

def seq (f : dim → ℝ) (i : ℕ) : ℝ :=
  if h : i < Fintype.card dim then f (order d ⟨i,h⟩) else 0

def desc := seq d d

end

def fan (f : d → ℝ) (k : ℕ) := pref (min k (Fintype.card d)) (desc f)
/-- Singular values of a Hermitian matrix are the absolute eigenvalues, sorted anew. -/
def ky (h : X.IsHermitian) (k : ℕ) := fan (fun i => |h.eigenvalues i|) k

def kyFanNorm (X : Mat d K) (k : ℕ) :=
  ky (CFC.sqrt_nonneg (Xᴴ * X)).posSemidef.isHermitian k

end Recht.Two
end

noncomputable section
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K}

open Recht Recht.Two
namespace UI4
lemma fourthPos (ha : ∀ i, 0 ≤ A i) : 0 ≤ S A ^ 4 := by
  have h := (posSemidef_conjTranspose_mul_self (S A * S A)).nonneg
  rw [conjTranspose_mul,sHerm ha] at h
  simpa only [pow_succ,pow_zero,one_mul,Matrix.mul_assoc] using h

lemma fourthHerm (ha : ∀ i, 0 ≤ A i) : (S A ^ 4).IsHermitian :=
  (fourthPos ha).posSemidef.isHermitian

def TopCommon (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  ∃ P : Mat d K, Proj P ∧ tr P = k ∧ S A * P = P * S A ∧
    tr (P*S A^4) = ky (fourthHerm ha) k ∧ ∀ i, A i * P = avg n • (S A * P)

section
variable {n k : ℕ} {A : Fin n → Mat d K}

theorem four_factor_norm (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) := by sorry

theorem four_factor_ky (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    kyFanNorm (F₄ A) k ≤ rate n * kyFanNorm (S A ^ 4) k := by sorry

theorem four_factor_eq_iff (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    kyFanNorm (F₄ A) k = rate n * kyFanNorm (S A ^ 4) k ↔ TopCommon ha k := by sorry

end

theorem relative_sandwich (hn : 4 ≤ n) {A : Fin n → Mat d K} (ha : ∀ i, 0 ≤ A i) :
    -((rate n * ‖S A‖^3) • S A) ≤ F₄ A ∧ F₄ A ≤ (rate n * ‖S A‖^3) • S A := by sorry

end UI4
end
