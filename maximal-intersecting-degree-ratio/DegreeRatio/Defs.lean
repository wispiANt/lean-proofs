module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

/-! Definitions, identical to those in `Challenge.lean`. -/

open Finset Filter Asymptotics
open scoped Nat Topology

namespace DegreeRatio

section Families
variable {V : Type} [Fintype V] [DecidableEq V]

/-- `F` is an intersecting family of `r`-sets, maximal among such families
(every `r`-set outside `F` is disjoint from a member of `F`), whose union is the whole ground set. -/
structure Admissible (r : ℕ) (F : Finset (Finset V)) : Prop where
  uniform : ∀ A ∈ F, A.card = r
  intersecting : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty
  maximal : ∀ G : Finset V, G.card = r → G ∉ F → ∃ A ∈ F, A ∩ G = ∅
  covers : ∀ x : V, ∃ A ∈ F, x ∈ A

/-- The number of members of `F` through `x`. -/
def degree (F : Finset (Finset V)) (x : V) : ℕ := (F.filter fun A => x ∈ A).card

/-- The maximum degree `Δ(F)`. -/
def maxDegree (F : Finset (Finset V)) : ℕ := univ.sup (degree F)

/-- The minimum degree `δ(F)`. -/
noncomputable def minDegree (F : Finset (Finset V)) : ℕ := ⨅ x : V, degree F x

/-- `R(F) = Δ(F)/δ(F)`. -/
noncomputable def ratio (F : Finset (Finset V)) : ℝ := (maxDegree F : ℝ) / (minDegree F : ℝ)

end Families

/-- The values of `R(F)` over admissible families of `r`-subsets of an `n`-element set. -/
def ratios (n r : ℕ) : Set ℝ := {R | ∃ F : Finset (Finset (Fin n)), Admissible r F ∧ ratio F = R}

/-- `M(n,r)`. By `isGreatest_M` this is a genuine maximum when `2 ≤ r` and `2r ≤ n`. -/
noncomputable def M (n r : ℕ) : ℝ := sSup (ratios n r)

/-- `E(n,r) = M(n,r) - (n-r+1)`, computed in the reals. -/
noncomputable def E (n r : ℕ) : ℝ := M n r - ((n : ℝ) - r + 1)

/-- Conjecture 2.3 of Nagy, Özkahya, Patkós and Vizer (arXiv 1109.1079): if `r = o(n)` then
`M(n,r) = Θ(n)`. For any such function `r`, eventually `2r ≤ n`. We require `r ≥ 2` eventually
because no admissible family exists for `r ≤ 1` and `n ≥ 2`. Lean's totalization is immaterial.
The constants in `Θ` may depend on the function `r`. -/
def Conjecture23 : Prop :=
  ∀ r : ℕ → ℕ, (∀ᶠ n in atTop, 2 ≤ r n ∧ 2 * r n ≤ n) →
    (fun n => (r n : ℝ)) =o[atTop] (fun n => (n : ℝ)) →
    (fun n => M n (r n)) =Θ[atTop] (fun n => (n : ℝ))

end DegreeRatio
