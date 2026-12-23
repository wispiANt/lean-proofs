module

public import DegreeRatio

public section

/-! Proofs of the statements in `Challenge.lean`. -/

open Finset Filter Asymptotics
open scoped Nat Topology

namespace DegreeRatio

/-! ### `M` is a maximum -/

/-- Every admissible family on a nonempty ground set has positive minimum degree. -/
theorem minDegree_pos {n r : ℕ} (hn : 0 < n) {F : Finset (Finset (Fin n))}
    (hF : Admissible r F) : 0 < minDegree F := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact hF.minDegree_pos

/-- `M(n,r)` is attained and bounds every ratio. -/
theorem isGreatest_M {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    (ratios n r).Finite ∧ IsGreatest (ratios n r) (M n r) :=
  ⟨ratios_finite n r, isGreatest_M_aux hr hn⟩

/-! ### A. The construction and the disproof -/

/-- A full-support maximal intersecting family with one vertex of degree `3` and another of degree
`3(n-r+1) + (r-3)!(r-2)³`. The subtraction `n - r` is exact, since `r ≤ n`. -/
theorem construction {n r : ℕ} (hr : 4 ≤ r) (hn : (r + 1).choose 2 - 2 ≤ n) :
    ∃ F : Finset (Finset (Fin n)), Admissible r F ∧ ∃ x y : Fin n,
      degree F x = 3 ∧ degree F y = 3 * (n - r + 1) + (r - 3)! * (r - 2) ^ 3 := construction_aux hr hn

/-- Conjecture 2.3 is false. -/
theorem not_conjecture23 : ¬ Conjecture23 := not_conjecture23_aux

/-- A stronger failure: with `r = ⌊√n⌋`, which is monotone, unbounded and `o(n)`, the quotient
`M(n,r)/n` tends to infinity along all `n`. -/
theorem superlinear_sqrt :
    (fun n => (Nat.sqrt n : ℝ)) =o[atTop] (fun n => (n : ℝ)) ∧
    Tendsto (fun n => M n (Nat.sqrt n) / (n : ℝ)) atTop atTop :=
  ⟨sqrt_isLittleO, superlinear_sqrt_aux⟩

/-- For a fixed rank the conclusion of the conjecture is true. -/
theorem fixed_rank_theta {r : ℕ} (hr : 2 ≤ r) :
    (fun n => M n r) =Θ[atTop] (fun n => (n : ℝ)) := fixed_rank_theta_aux hr

/-! ### B. The size of the excess -/

/-- The bound given by the source's proof of Theorem 1.1(i), which states `M ≤ n + r^r`:
`M ≤ (n-r+1) + r^r`. -/
theorem M_le {n r : ℕ} (hr : 2 ≤ r) (hn : 2 * r ≤ n) :
    M n r ≤ ((n : ℝ) - r + 1) + (r : ℝ) ^ r := M_le_aux hr hn

/-- `log E(n,r) = r log min(r,n/r) + O(r)`, uniformly for `r ≥ 4` and `n ≥ 8r`. The lower bound on
`log E` is positive only when `min(r,n/r) > e⁴`, about `54.6`. Below that the separate conclusion
`E > 0` carries the information. -/
theorem excess_log {n r : ℕ} (hr : 4 ≤ r) (hn : 8 * r ≤ n) :
    0 < E n r ∧
    (r : ℝ) * Real.log (min (r : ℝ) ((n : ℝ) / r)) - 4 * r ≤ Real.log (E n r) ∧
    Real.log (E n r) ≤ (r : ℝ) * Real.log (min (r : ℝ) ((n : ℝ) / r)) + r := excess_log_aux hr hn

/-! ### C. Eventual exact linearity -/

/-- For each fixed `r ≥ 4` the excess is a positive rational constant from `n = 2r^(r+1)` on. -/
theorem eventually_exact {r : ℕ} (hr : 4 ≤ r) :
    ∃ C : ℚ, 0 < C ∧ ∀ n : ℕ, 2 * r ^ (r + 1) ≤ n → M n r = (n : ℝ) - r + 1 + (C : ℝ) :=
  eventually_exact_aux hr

end DegreeRatio
