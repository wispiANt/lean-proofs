module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Uniform cross-intersection and full stars. -/
open Finset

namespace UniformCross

/-- `F 0, …, F (r-1)` are r-cross t-intersecting: `|X 0 ∩ … ∩ X (r-1)| ≥ t` for every choice
`X i ∈ F i`. -/
def CrossIntersecting {n r : ℕ} (t : ℕ) (F : Fin r → Finset (Finset (Fin n))) : Prop :=
  ∀ X : Fin r → Finset (Fin n), (∀ i, X i ∈ F i) →
    t ≤ (univ.filter fun x => ∀ i, x ∈ X i).card

/-- Every member of every family has exactly `k` elements. -/
def Uniform {n r : ℕ} (k : ℕ) (F : Fin r → Finset (Finset (Fin n))) : Prop :=
  ∀ i, ∀ X ∈ F i, X.card = k

/-- The full star of `T`: all `k`-subsets of `[n]` that contain `T`. -/
def fullStar {n : ℕ} (k : ℕ) (T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun X => X.card = k ∧ T ⊆ X

end UniformCross
