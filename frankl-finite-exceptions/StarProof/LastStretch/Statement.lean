module

public import StarProof.LargeK.Statement
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Partition definitions extending StarProof.LargeK.Statement. -/
open Finset

namespace UniformCross

/-- `D` is closed under replacing an element by a smaller point that is not in the set. -/
def LeftShifted {n : ℕ} (D : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ D, ∀ y ∈ A, ∀ x, x < y → x ∉ A → insert x (A.erase y) ∈ D

/-- The proportion of the `u`-subsets of `[n]` that are missing from the family `D` of `u`-sets. -/
noncomputable def missing {n : ℕ} (u : ℕ) (D : Finset (Finset (Fin n))) : ℝ :=
  1 - (D.card : ℝ) / n.choose u

/-- The proportion of the `u`-subsets of `[n]` through the last point that lie in the family `D`
of `u`-sets. -/
noncomputable def lastShare {n : ℕ} (u : ℕ) (D : Finset (Finset (Fin n))) : ℝ :=
  ((D.filter fun A => ∃ x ∈ A, x.val + 1 = n).card : ℝ) / (n - 1).choose (u - 1)

end UniformCross
