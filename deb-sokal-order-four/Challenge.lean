module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Deb–Sokal Conjecture 1.7(a,b) through size four
See arXiv:2507.18959v1, pp. 8–9 and 12–13. The recurrence extends the
integer parameter to real r ≥ 1. Rows and columns need only be strictly
increasing. The second theorem covers the literal reversal at row zero.
-/

@[expose] public section

noncomputable section
namespace EulerianMinors

/-- Higher-order Eulerian numbers by Deb and Sokal (1.25), with zero-based indices. -/
def eulerian (r : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n+1, 0 => eulerian r n 0
  | n+1, k+1 =>
      (r*((n:ℝ)+1) - (k+1:ℝ) - (r-1)) * eulerian r n k +
      ((k+1:ℝ)+1) * eulerian r n (k+1)

/-- Shifted reversal with a unit first row as on pp. 8–9. -/
def shifted (r : ℝ) (n k : ℕ) : ℝ :=
  if n = 0 then (if k = 0 then 1 else 0)
  else if k < n then eulerian r n (n-k-1) else 0

/-- Nonnegativity and exact strictness for both orientations through size four. -/
theorem both_four {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ 4)
    (u c : Fin m → ℕ) (hu : StrictMono u) (hc : StrictMono c) :
    let F := Matrix.of fun i j => eulerian r (u i) (c j)
    let R := Matrix.of fun i j => shifted r (u i) (c j)
    let admissible := ∀ i, c i < u i ∨ (u i = 0 ∧ c i = 0)
    (0 ≤ F.det ∧ (0 < F.det ↔ admissible)) ∧
    (0 ≤ R.det ∧ (0 < R.det ↔ admissible)) := by
  sorry

/-- The index formula n−k−1 taken literally, without the modification at n = 0. -/
theorem zero_row {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ 4)
    (u c : Fin m → ℕ) (hu : StrictMono u) (hc : StrictMono c) :
    let M := Matrix.of fun i j => if c j < u i then eulerian r (u i) (u i-c j-1) else 0
    0 ≤ M.det ∧ (0 < M.det ↔ ∀ i, c i < u i) := by
  sorry

end EulerianMinors
