module

public import Mathlib.Algebra.BigOperators.Field
public import Trace

@[expose] public section

open Finset
noncomputable section
namespace TwoColours

/-- The weighted trace condition. A single index family suffices, with zero
weights for traces missing from either system. -/
def Weighted (r : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Family V) (w z : Finset V → ℝ),
    (∀ S ∈ T, S.card < r) → (∀ S ∈ T, 0 ≤ w S) → (∀ S ∈ T, 0 ≤ z S) →
    (∑ S ∈ T, ∑ U ∈ T, w S * z U *
      (1 - (if Disjoint S U then 0 else 1) / 128)) ≤ 1 →
    ∃ (x : V → ℝ) (p : ℝ), (∀ i, x i = 0 ∨ x i = 1) ∧ p ∈ Set.Icc (0:ℝ) 1 ∧
      2^r * traceLoad r T w x p ≤ 1 ∧
      2^r * traceLoad r T z (blue x) (1-p) ≤ 1

end TwoColours
