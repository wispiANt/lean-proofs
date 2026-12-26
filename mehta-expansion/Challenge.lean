module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Order.Interval.Finset.Fin

/-! Edge expansion and spectral gap in finite dimensions. -/
@[expose] public section

noncomputable section
namespace Mehta
open Finset Matrix Polynomial
open scoped Classical

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
variable {n : ℕ}

/-- Doubly stochastic, with nonnegative real entries. -/
def Stochastic (A : Mat n) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)

/-- Remove exactly one Perron root before taking the least real-part deficit. -/
def deficits (A : Mat n) : Finset ℝ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.erase 1).toFinset.image (fun z => 1 - z.re)

def gap (A : Mat n) : ℝ := sInf (deficits A : Set ℝ)

def cuts (n : ℕ) := {S : Finset (Fin n) | 0 < S.card ∧ 2 * S.card ≤ n}

def ratio (A : Mat n) (S : Finset (Fin n)) :=
  (∑ i ∈ S, ∑ j ∈ Sᶜ, A i j) / (S.card : ℝ)

def expansion (A : Mat n) := sInf (ratio A '' cuts n)

def ratios (n : ℕ) : Set ℝ :=
  {x | ∃ A : Mat n, Stochastic A ∧ 0 < gap A ∧ expansion A / gap A = x}

/-- Definition 4.1 on the domain where the quotient is defined. -/
def Γ (n : ℕ) : ℝ := sInf (ratios n)

theorem separation (hn : 2 ≤ n) :
    ∃ A : Mat n, Stochastic A ∧ gap A = 1 ∧
      gap A / (4*n) ≤ expansion A ∧ expansion A ≤ 2 * gap A / n := by
  sorry

theorem gamma_upper (hn : 2 ≤ n) : Γ n ≤ 2 / n := by
  sorry

theorem gamma_lower (hn : 2 ≤ n) : 1 / (4*n : ℝ) ≤ Γ n := by
  sorry

theorem question_two (hn : 2 ≤ n) : 1 / (15*n : ℝ) ≤ Γ n ∧ Γ n ≤ 2 / n := by
  sorry

end Mehta
