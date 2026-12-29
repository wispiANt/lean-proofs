module
-- Extracted from positive-drift-product/Challenge.lean, b69371785baa3823f46c8fb8cc584c3c501b9a66 (Apache 2.0).

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
open Finset
namespace EF
abbrev PointSet (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (PointSet n)
variable {n r : ℕ}

/-- Every choice of one set per row has at least `t` common labels. Choices may repeat. -/
def Cross (t : ℕ) (F : Fin r → Family n) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

/-- All sets missing at most `a` points of `C`. -/
def omissions (C : PointSet n) (a : ℕ) : Family n :=
  univ.filter fun X => (C \ X).card ≤ a

def S {R : Type} [CommSemiring R] (w : R) (m a : ℕ) : R :=
  ∑ j ∈ range (a+1), (m.choose j : R) * w^j

noncomputable section
/-- The product measure of a family with inclusion probability `p`. -/
def μ (p : ℝ) (F : Family n) := ∑ X ∈ F, p^X.card * (1-p)^(n-X.card)
def odds (p : ℝ) := (1-p)/p
/-- The probability of missing at most `a` of `m` labels. -/
def W (p : ℝ) (m a : ℕ) := p^m * S (odds p) m a

end
end EF
noncomputable section
open EF
namespace CrossMany
variable {r n s k : ℕ}

def Valid (p : Fin r → ℝ) := ∀ i, 0 < p i ∧ p i < 1
def score (p : Fin r → ℝ) (F : Fin r → Family n) := ∏ i, μ (p i) (F i)
end CrossMany
end
