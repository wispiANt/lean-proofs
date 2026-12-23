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

/-!
# Maximum/minimum degree ratio of maximal intersecting families: statements

Source: Z. L. Nagy, L. Özkahya, B. Patkós, M. Vizer, *On the ratio of maximum and minimum degree in
maximal intersecting families*, arXiv 1109.1079v1, Discrete Math. 313 (2013) 207-211. The function
`M(n,r)` is defined on p. 2 of the preprint and Conjecture 2.3 is on p. 4 (p. 208 and p. 209 of the
article).

The conjecture is false for `r = ⌊√n⌋` (`not_conjecture23`, `superlinear_sqrt`) and its
conclusion is true for each fixed `r ≥ 2` (`fixed_rank_theta`). Earlier work already implies the disproof
in part of the range, see `README.md`.

This file has the definitions and the statements only. Proofs are in `Solution.lean`.
-/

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

/-! ### `M` is a maximum -/

/-- Every admissible family on a nonempty ground set has positive minimum degree. -/
theorem minDegree_pos {n r : ℕ} (hn : 0 < n) {F : Finset (Finset (Fin n))}
    (hF : Admissible r F) : 0 < minDegree F := sorry

/-- `M(n,r)` is attained and bounds every ratio. -/
theorem isGreatest_M {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    (ratios n r).Finite ∧ IsGreatest (ratios n r) (M n r) := sorry

/-! ### A. The construction and the disproof -/

/-- A full-support maximal intersecting family with one vertex of degree `3` and another of degree
`3(n-r+1) + (r-3)!(r-2)³`. The subtraction `n - r` is exact, since `r ≤ n`. -/
theorem construction {n r : ℕ} (hr : 4 ≤ r) (hn : (r + 1).choose 2 - 2 ≤ n) :
    ∃ F : Finset (Finset (Fin n)), Admissible r F ∧ ∃ x y : Fin n,
      degree F x = 3 ∧ degree F y = 3 * (n - r + 1) + (r - 3)! * (r - 2) ^ 3 := sorry

/-- Conjecture 2.3 is false. -/
theorem not_conjecture23 : ¬ Conjecture23 := sorry

/-- A stronger failure: with `r = ⌊√n⌋`, which is monotone, unbounded and `o(n)`, the quotient
`M(n,r)/n` tends to infinity along all `n`. -/
theorem superlinear_sqrt :
    (fun n => (Nat.sqrt n : ℝ)) =o[atTop] (fun n => (n : ℝ)) ∧
    Tendsto (fun n => M n (Nat.sqrt n) / (n : ℝ)) atTop atTop := sorry

/-- For a fixed rank the conclusion of the conjecture is true. -/
theorem fixed_rank_theta {r : ℕ} (hr : 2 ≤ r) :
    (fun n => M n r) =Θ[atTop] (fun n => (n : ℝ)) := sorry

/-! ### B. The size of the excess -/

/-- The bound given by the source's proof of Theorem 1.1(i), which states `M ≤ n + r^r`:
`M ≤ (n-r+1) + r^r`. -/
theorem M_le {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    M n r ≤ ((n : ℝ) - r + 1) + (r : ℝ) ^ r := sorry

/-- `log E(n,r) = r log min(r,n/r) + O(r)`, uniformly for `r ≥ 4` and `n ≥ 8r`. The lower bound on
`log E` is positive only when `min(r,n/r) > e⁴`, about `54.6`. Below that the separate conclusion
`E > 0` carries the information. -/
theorem excess_log {n r : ℕ} (hr : 4 ≤ r) (hn : 8 * r ≤ n) :
    0 < E n r ∧
    (r : ℝ) * Real.log (min (r : ℝ) ((n : ℝ) / r)) - 4 * r ≤ Real.log (E n r) ∧
    Real.log (E n r) ≤ (r : ℝ) * Real.log (min (r : ℝ) ((n : ℝ) / r)) + r := sorry

/-! ### C. Eventual exact linearity -/

/-- For each fixed `r ≥ 4` the excess is a positive rational constant from `n = 2r^(r+1)` on. -/
theorem eventually_exact {r : ℕ} (hr : 4 ≤ r) :
    ∃ C : ℚ, 0 < C ∧ ∀ n : ℕ, 2 * r ^ (r + 1) ≤ n → M n r = (n : ℝ) - r + 1 + (C : ℝ) := sorry

end DegreeRatio
