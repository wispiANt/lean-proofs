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

namespace EF

theorem feasible (n r t d : ℕ) (hr : 0 < r) (ht : 0 < t) (hd : 0 < d)
    (hn : n = r*d+t-1) : admissible r t (H n r d) := by sorry

theorem overlong (n r t d i : ℕ) (hr : 0 < r) (ht : 0 < t) (hd : 0 < d)
    (hn : n = r*d+t-1) (hi : d ≤ i) : G n r t i ⊆ G n r t (d-1) := by sorry

theorem witnessSix (i : ℕ) : μ (5/6) (G 6 3 1 i) < μ (5/6) (H 6 3 2) := by sorry

set_option maxRecDepth 10000
theorem witnessEleven (i : ℕ) : μ (24/25) (G 11 5 2 i) < μ (24/25) (H 11 5 2) := by sorry

theorem refutation : ¬ conjecture := by sorry

theorem sixValue (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    optimum 6 3 1 p (max p (max (p^4 + 4*p^3*(1-p))
      (p^6 + 6*p^5*(1-p) + 10*p^4*(1-p)^2))) := by sorry

theorem fixedBias (r : ℕ) (hr : 3 ≤ r) (p : ℝ) (hp : (r-1 : ℝ)/r < p) (hu : p < 1) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ i, μ p (G (r*d) r 1 i) < μ p (H (r*d) r d) := by sorry

theorem rigidity (r d : ℕ) (hr : 3 ≤ r) (hd : 2 ≤ d) (p : ℝ)
    (hp : 0 < p) (hu : p < 1) (hl : 0 < odds p) (hs : odds p < 1 / 2^(r*d)) :
    optimum (r*d) r 1 p (μ p (H (r*d) r d)) ∧
    ∀ F : Family (r*d), admissible r 1 F →
      (μ p F = μ p (H (r*d) r d) ↔ ∃ e, F = relabel (H (r*d) r d) e) := by sorry

end EF
