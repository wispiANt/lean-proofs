module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section


/-! Statement primitives adapted from the Apache-2.0 erdos-frankl-cross EF.Challenge. The finite counterexamples use supercritical bias. The six-point formula covers every 0 < p < 1. -/
open Finset
namespace EF
abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)
variable {n r : ℕ}

def Cross (t : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

noncomputable section
def μ (p : ℝ) (F : Family n) := ∑ X ∈ F, p^X.card * (1-p)^(n-X.card)
def odds (p : ℝ) := (1-p)/p

def admissible (r t : ℕ) (F : Family n) : Prop := Cross t (fun _ : Fin r => F)

def initial (n k : ℕ) : PointSet n := univ.filter fun x => x.val < k

def G (n r t i : ℕ) : Family n :=
  univ.filter fun X => t + (r-1)*i ≤ (X ∩ initial n (t+r*i)).card

def H (n r d : ℕ) : Family n :=
  univ.filter fun X => Xᶜ.card < d ∨ (Xᶜ.card = d ∧ Xᶜ ⊆ initial n (r*d-1))

def optimum (n r t : ℕ) (p v : ℝ) : Prop :=
  (∃ F : Family n, admissible r t F ∧ μ p F = v) ∧
  ∀ F : Family n, admissible r t F → μ p F ≤ v

def conjecture : Prop :=
  ∀ n r t : ℕ, 0 < r → 0 < t → t ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
    ∃ i, optimum n r t p (μ p (G n r t i)) ∧ ∀ j, μ p (G n r t j) ≤ μ p (G n r t i)

def relabel (F : Family n) (e : Equiv.Perm (Fin n)) : Family n :=
  F.image fun X => X.map e.toEmbedding

end
end EF
