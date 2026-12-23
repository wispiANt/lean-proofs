module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold

public import Mathlib.Algebra.Order.Antidiag.Pi

@[expose] public section


/-! Statement primitives adapted from the Apache-2.0 erdos-frankl-cross EF.Challenge. Extracted here from biased-many for the unequal-bias statement. -/
open Finset
namespace EF
abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)
variable {n r : ℕ}

def Cross (t : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

def omissions (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (C \ X).card ≤ a

def S {R : Type} [CommSemiring R] (w : R) (m a : ℕ) : R :=
  ∑ j ∈ range (a+1), (m.choose j : R) * w^j

noncomputable section
def μ (p : ℝ) (F : Family n) := ∑ X ∈ F, p^X.card * (1-p)^(n-X.card)
def odds (p : ℝ) := (1-p)/p
def W (p : ℝ) (m a : ℕ) := p^m * S (odds p) m a

end
end EF

open Finset
namespace Unequal
open EF
noncomputable section
variable {n r : ℕ}

/-- A block size `m` in `[t,n]` with row caps of total `m-t`. Caps need not be balanced. -/
def data (r n t : ℕ) : Finset (ℕ × (Fin r → ℕ)) :=
  (Icc t n).biUnion fun m => (piAntidiag univ (m-t)).image fun a => (m,a)

/-- Product of the row measures of the model with block size `d.1` and caps `d.2`. -/
def value (p : Fin r → ℝ) (d : ℕ × (Fin r → ℕ)) : ℝ := ∏ i, W (p i) d.1 (d.2 i)

/-- Row `i` consists of all sets omitting at most `d.2 i` points of one common `d.1`-set. -/
def Model (d : ℕ × (Fin r → ℕ)) (F : Fin r → Family n) : Prop :=
  ∃ C : PointSet n, C.card = d.1 ∧ ∀ i, F i = omissions C (d.2 i)

/-- Exact maximum, attained, with every equality case. -/
def Result (p : Fin r → ℝ) (n t : ℕ) : Prop :=
  ∃ M : ℝ, (∀ d ∈ data r n t, value p d ≤ M) ∧ (∃ d ∈ data r n t, value p d = M) ∧
    (∃ F : Fin r → Family n, Cross t F ∧ ∏ i, μ (p i) (F i) = M) ∧
    ∀ F : Fin r → Family n, Cross t F → ∏ i, μ (p i) (F i) ≤ M ∧
      (∏ i, μ (p i) (F i) = M ↔ ∃ d ∈ data r n t, value p d = M ∧ Model d F)

theorem unequal_product (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : Fin r → ℝ) (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1)
    (hc : 5/2 ≤ ∑ i, (1-p i)) : Result p n t := by sorry

end
end Unequal
