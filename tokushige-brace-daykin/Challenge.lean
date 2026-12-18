module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

section
/-! Independent statements. These propositions assert no results. -/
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

noncomputable section
def μ (p : ℝ) (F : Family n) := ∑ X ∈ F, p^X.card * (1-p)^(n-X.card)
def odds (p : ℝ) := (1-p)/p
end
end EF
end

section
/-! Tokushige, arXiv:2203.17158v2, pp. 1–3, 25–26, §6.1 Conjecture 2.
Repeated choices are allowed. All statements below are definitions only. -/
namespace Brace
open EF Filter
noncomputable section

def Feasible (r : ℕ) {n : ℕ} (A : Family n) : Prop :=
  Cross 1 (fun _ : Fin r => A) ∧ ∀ i : Fin n, ∃ X ∈ A, i ∉ X

def value (r : ℕ) (p : ℝ) : ℝ := p ^ r * ((r : ℝ) + 1 - r * p)

def maximum (r n : ℕ) (p : ℝ) : ℝ :=
  sSup (insert 0 {m : ℝ | ∃ A : Family n, Feasible r A ∧ μ p A = m})

def Half : Prop :=
  ∀ r n : ℕ, 2 ≤ r → r + 1 ≤ n → ∀ A : Family n, Feasible r A →
    2 ^ (r + 1) * A.card ≤ (r + 2) * 2 ^ n

def Bound : Prop :=
  ∀ r n : ℕ, 2 ≤ r → r + 1 ≤ n → ∀ p : ℝ, 1 / (r : ℝ) ≤ p → p ≤ 1 / 2 →
    ∀ A : Family n, Feasible r A → μ p A ≤ value r p

def Witness : Prop :=
  ∀ r n : ℕ, 2 ≤ r → r + 1 ≤ n → ∀ p : ℝ, 1 / (r : ℝ) ≤ p → p ≤ 1 / 2 →
    ∃ C : PointSet n, C.card = r + 1 ∧ Feasible r (omissions C 1) ∧
      μ p (omissions C 1) = value r p

def FiniteMaximum : Prop :=
  ∀ r n : ℕ, 2 ≤ r → r + 1 ≤ n → ∀ p : ℝ, 1 / (r : ℝ) ≤ p → p ≤ 1 / 2 →
    maximum r n p = value r p

def SourceLimit : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ p : ℝ, 1 / (r : ℝ) ≤ p → p ≤ 1 / 2 →
    Tendsto (fun n => maximum r n p) atTop (nhds (value r p))

end
end Brace
end

namespace Brace

theorem half : Half := by sorry
theorem bound : Bound := by sorry
theorem witness : Witness := by sorry
theorem finite_maximum : FiniteMaximum := by sorry
theorem source_limit : SourceLimit := by sorry

end Brace
