module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Uniform star bounds of Frankl and Wang (arXiv:2603.07991v2, pp. 1, 25)
and Tokushige (J. Algebraic Combin. 38, p. 655). -/
namespace ExactEKR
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

def star (n k t : ℕ) := (n-t).choose (k-t)

def FranklWang : Prop :=
  ∀ n k r t : ℕ, 2 ≤ r → 1 ≤ t → t ≤ k → k ≤ n → t+r ≤ n →
    (r-1)*(n-k) > k-t → (B n k r t 1).card ≤ star n k t →
    ∀ F : Family n, Uniform k F → Wise r t F → F.card ≤ star n k t

noncomputable def threshold (p : ℝ) (r : ℕ) :=
  ((p ^ (r-1))⁻¹ - p) / (1-p) - (r : ℝ)

def Tokushige : Prop :=
  ∀ n k r t : ℕ, 2 ≤ r → 1 ≤ t → t ≤ k → k ≤ n →
    ∀ p : ℝ, p = (k : ℝ) / n → 0 < p → p ≤ ((r : ℝ)-1)/r →
    (t : ℝ) ≤ threshold p r →
    ∀ F : Fin r → Family n, (∀ j, Uniform k (F j)) → Cross t F →
      (∏ j, (F j).card) ≤ star n k t ^ r

end ExactEKR
