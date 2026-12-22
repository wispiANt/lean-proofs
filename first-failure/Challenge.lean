module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/- Adapted from our uniform counterexamples. See README for credit. -/
/-! Block families and repeated intersection follow Frankl and Wang (arXiv:2603.07991v2,
Definitions 1.1 and 6.1, pp. 1 and 25). We add product weights and a layer predicate. -/
namespace FirstFailure
open Finset

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def block (n d : ℕ) : Finset (Fin n) := univ.filter fun x => x.val < d

def Uniform {n : ℕ} (k : ℕ) (F : Family n) : Prop := ∀ A ∈ F, A.card = k

/-- The level of Definition 6.1, used for t + r*s ≤ n. -/
def B (n k r t s : ℕ) : Family n :=
  (univ.powersetCard k).filter fun A => (block n (t + r*s) \ A).card ≤ s

def common {n r : ℕ} (A : Fin r → Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => ∀ j, x ∈ A j

def Cross {n r : ℕ} (t : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ A : Fin r → Finset (Fin n), (∀ j, A j ∈ F j) → t ≤ (common A).card

def Wise {n : ℕ} (r t : ℕ) (F : Family n) : Prop :=
  Cross t (fun _ : Fin r => F)

/-- Product probability grouped by the number of omitted coordinates.
For r ≥ 3 and i ≤ s we have i ≤ t + r*s. -/
noncomputable def W (r t s : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ range (s+1), ((t+r*s).choose i : ℝ) * (1-p)^i * p^(t+r*s-i)

def Layer (h r t : ℕ) (p : ℚ) (n k : ℕ) : Prop :=
  t+r*h ≤ n ∧ t ≤ k ∧
  (B n k r t 0).card = (n-t).choose (k-t) ∧
  (∀ s : ℕ, 1 ≤ s → s < h → (B n k r t s).card < (B n k r t 0).card) ∧
  (B n k r t 0).card < (B n k r t h).card ∧
  Uniform k (B n k r t h) ∧ Wise r t (B n k r t h) ∧
  (r-1)*(n-k) > k-t ∧
  ((r : ℝ)-1)*(n-k : ℝ) - (k-t : ℝ) = (r*(1-(p : ℝ))-1)*n+t

end FirstFailure

/-! Original extension for the classical Frankl–Wang block models. -/
namespace FirstFailure

theorem prescribed (h : ℕ) (hh : 2 ≤ h) :
    ∃ (r t : ℕ) (p : ℚ), 3 ≤ r ∧ 1 ≤ t ∧ 0 < p ∧ p < 1 - 1/(r : ℚ) ∧
      0 < (r : ℝ)*(1-(p : ℝ))-1 ∧
      W r t 0 p = (p : ℝ)^t ∧
      (∀ s : ℕ, 1 ≤ s → s < h → W r t s p < W r t 0 p) ∧
      W r t 0 p < W r t h p ∧
      (∀ M : ℕ, ∃ n k : ℕ, M ≤ n ∧ p.den ∣ n ∧ k ≤ n ∧ (k : ℚ) = p*n) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, k ≤ n → (k : ℚ) = p*n → Layer h r t p n k := by
  sorry

end FirstFailure
