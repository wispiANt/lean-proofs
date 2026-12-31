module
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace Barvinok
open Real

variable {n g k : ℕ}

/-- Independent labelings encode arbitrary permutations of rows and columns. -/
def blocks (r c : Fin n ≃ Fin g × Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (r i).1 = (c j).1 then (k : ℝ)⁻¹ else 0

def budget (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

def B (s : ℝ) := 1 + log s + s * log (Gamma (1 + s⁻¹))

/-- Sharp diffuse Frobenius bound, including zero permanent. -/
theorem sharp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1)
    (hg : budget A ≤ γ) (hp : 0 < γ / n) (hd : γ / n ≤ 1/1000000000) :
    A.permanent ≤ exp (n * (B (γ / n) - 1)) := by sorry

/-- The logarithmic version uses positivity because Real.log 0 = 0. -/
theorem sharp_log {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1)
    (hg : budget A ≤ γ) (hp : 0 < γ / n) (hd : γ / n ≤ 1/1000000000)
    (hper : 0 < A.permanent) :
    log A.permanent ≤ n * (B (γ / n) - 1) := by sorry

/-- The factorization n = g*k records the integer divisibility condition. -/
theorem exact_maximum {n g k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1)
    (hg : budget A ≤ g) (hsize : n = g*k) (hk : 1000000000 ≤ k) :
    A.permanent ≤ ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g ∧
    (A.permanent = ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g ↔
      ∃ r c : Fin n ≃ Fin g × Fin k, A = blocks r c) := by sorry

theorem attained {n g k : ℕ} (hsize : n = g*k) (hk : 0 < k) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ A i j) ∧
      (∀ i, ∑ j, A i j = 1) ∧ budget A = g ∧
      A.permanent = ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g := by sorry

/-- Explicit uniform upper half of OWR 44/2008 §9. For each fixed real γ ≥ 1
the two size restrictions eventually hold and the relative error is Oγ(1/n). -/
theorem asymptotic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, ∑ j, A i j = 1)
    (hg : budget A ≤ γ) (hγ : 1 ≤ γ) (hd : 1000000000*γ ≤ n) (hs : 6*γ^2 ≤ n) :
    A.permanent ≤ exp (-(n:ℝ)) * (2*π*n/γ)^(γ/2) * (1+6*γ^2/n) := by sorry
end Barvinok
