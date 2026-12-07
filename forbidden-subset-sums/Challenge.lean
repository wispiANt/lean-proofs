module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-! The extremal function and the limit statement, independent of the solution. -/

namespace EStarQuarterLimit
open Finset Filter Topology
open scoped Classical

def Avoids (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ X ⊆ A, X.sum id = n → X = ∅

noncomputable def Avoiders (M n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 M).powerset).filter fun A => Avoids A n

noncomputable def F (M n : ℕ) : ℕ := (Avoiders M n).sup Finset.card

open Filter Topology in
/-- The quarter-limit on the congruence class of 6 modulo 12. -/
theorem quarter_limit_filter :
    Tendsto (fun n : ℕ => (F ⌊(2/3 : ℝ)*n⌋₊ n : ℝ)/(n : ℝ))
      (atTop ⊓ Filter.principal {n : ℕ | n % 12 = 6}) (𝓝 (1/4 : ℝ)) := by
  sorry

end EStarQuarterLimit
