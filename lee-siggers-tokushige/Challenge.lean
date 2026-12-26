module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
namespace LST
noncomputable section
abbrev Point (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Point n)
variable {n : ℕ}

def Cross (t : ℕ) (A B : Family n) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, t ≤ (a ∩ b).card

def Increasing (A : Family n) : Prop :=
  ∀ a ∈ A, ∀ b, a ⊆ b → b ∈ A

def dual (A : Family n) : Family n := univ.filter fun b => bᶜ ∉ A

def μ (p : ℝ) (A : Family n) : ℝ :=
  ∑ a ∈ A, p ^ a.card * (1 - p) ^ (n - a.card)

/-- Probability of at most i omissions from m labels. -/
def H (p : ℝ) (m i : ℕ) : ℝ :=
  ∑ k ∈ range (i + 1), (m.choose k : ℝ) * p ^ (m - k) * (1 - p) ^ k

def G (p : ℝ) (t j : ℕ) : ℝ := H p (t + 2*j) j

def block (t j : ℕ) (I : Point n) : Family n :=
  univ.filter fun a => t + j ≤ (a ∩ I).card

/-- Closed interval, cross multiplied. At r = 0 the lower test is automatic. -/
def Wins (p : ℝ) (t r : ℕ) : Prop :=
  (r : ℝ) ≤ p * (t + 2 * (r : ℝ) - 1) ∧
  p * (t + 2 * (r : ℝ) + 1) ≤ r + 1

def Common (t j : ℕ) (A B : Family n) : Prop :=
  ∃ I : Point n, I.card = t + 2*j ∧ A = block t j I ∧ B = block t j I
end
end LST

namespace LST

def Below : Prop :=
  ∀ (n t r : ℕ) (p : ℝ), 1 ≤ t → 0 < p → p < 1/2 → Wins p t r →
    ∀ A B : Family n, Cross t A B →
      μ p A * μ p B ≤ G p t r ^ 2 ∧
      (μ p A * μ p B = G p t r ^ 2 ↔ ∃ j, Wins p t j ∧ Common t j A B)

def Half : Prop :=
  ∀ n (A B : Family n), Cross 1 A B →
    μ (1/2) A * μ (1/2) B ≤ 1/4 ∧
    (μ (1/2) A * μ (1/2) B = 1/4 ↔
      Increasing A ∧ μ (1/2) A = 1/2 ∧ B = dual A)

def MainStatement : Prop :=
  Below ∧ Half ∧ (∀ r, G (1/2) 1 r = 1/2) ∧
  (∀ n t (A B : Family n), 1 ≤ t → Cross t A B →
    (μ 0 A * μ 0 B = 0) ∧ (n < t → ∀ p, μ p A * μ p B = 0))
end LST

open Finset
namespace LST
noncomputable section
variable {n : ℕ}

def D (n i : ℕ) : Family n := univ.filter fun a => n - i ≤ a.card

/-- The entry v and all its realizations, before comparing entries. -/
def Entry (t : ℕ) (p v : ℝ) (A B : Family n) : Prop :=
  (∃ j, v = G p t j ^ 2 ∧ Common t j A B) ∨
  (∃ i : ℕ, 1 ≤ i ∧ n + 1 = t + 2*i ∧ v = H p n (i-1) * H p n i ∧
    ((A = D n (i-1) ∧ B = D n i) ∨ (B = D n (i-1) ∧ A = D n i)))

def Listed (n t : ℕ) (p v : ℝ) : Prop :=
  (∃ j, t + 2*j ≤ n ∧ v = G p t j ^ 2) ∨
  (∃ i : ℕ, 1 ≤ i ∧ n + 1 = t + 2*i ∧ v = H p n (i-1) * H p n i)

def Exact (n t : ℕ) (p v : ℝ) (models : Family n → Family n → Prop) : Prop :=
  (∃ A B : Family n, Cross t A B ∧ μ p A * μ p B = v) ∧
  ∀ A B : Family n, Cross t A B →
    μ p A * μ p B ≤ v ∧ (μ p A * μ p B = v ↔ models A B)

def middle (n : ℕ) : Family n := univ.filter fun a => 2*a.card = n

def majority (n : ℕ) : Family n := univ.filter fun a => n < 2*a.card

def Split (A B : Family n) : Prop :=
  ∃ S : Family n, S ⊆ middle n ∧ 2*S.card = (middle n).card ∧
    A = majority n ∪ S ∧ B = dual A

def FiniteStatement : Prop :=
  ∀ n t (p : ℝ), 1 ≤ t → 0 ≤ p → p ≤ 1 →
  ((n < t ∨ p = 0) → Exact n t p 0 (fun _ _ => True)) ∧
  (t ≤ n → p = 1 → Exact n t p 1 (fun A B => univ ∈ A ∧ univ ∈ B)) ∧
  (t ≤ n → 0 < p → p < 1 →
    (2 ≤ t → ∃ v, Listed n t p v ∧ (∀ u, Listed n t p u → u ≤ v) ∧
      Exact n t p v (Entry t p v)) ∧
    (t = 1 →
      (p < 1/2 → Exact n t p (p^2) (Common 1 0)) ∧
      (p = 1/2 → Exact n t p (1/4)
        (fun A B => Increasing A ∧ μ p A = 1/2 ∧ B = dual A)) ∧
      (1/2 < p → Exact n t p ((μ p (majority n) + μ p (middle n) / 2)^2) Split)))
end
end LST

namespace LST

/-- Lee, Siggers and Tokushige, Conjecture 1 in the full-binomial-tail convention, with equality and boundary cases. -/
theorem lee_siggers_tokushige : MainStatement := by sorry

/-- Frankl and Tokushige, Problem 12.11 for two equal biases, including all optimizers. -/
theorem fixed_dimension : FiniteStatement := by sorry

end LST
