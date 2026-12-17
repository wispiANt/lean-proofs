module

public import Mathlib

@[expose] public section

-- Adapted from Lean4Human GKWSingletonLogRatio Target.lean (Apache-2.0).
-- Added module header, positivity, sharp limit and explicit bounds.
open Filter Topology
open scoped Classical

abbrev GKWPoint (q d : ℕ) := Fin d → Fin q

def gkwCube {q d : ℕ} (B : Set (GKWPoint q d)) (r : ℕ) : Prop :=
  ∃ (S : Finset (Fin d)) (a : GKWPoint q d),
    S.card = r ∧ B = {x | ∀ i, i ∉ S → x i = a i}

def gkwPartitions (q d : ℕ) (D : Set ℕ) (A : Set (GKWPoint q d)) :=
  {P : Set (Set (GKWPoint q d)) |
    (∀ B ∈ P, ∃ r ∈ D, gkwCube B r) ∧
    P.Pairwise Disjoint ∧ ⋃₀ P = A}

noncomputable def gkwF (q d : ℕ) (D : Set ℕ) : ℝ :=
  (gkwPartitions q d D Set.univ).ncard

noncomputable def gkwN (d : ℕ) : ℝ := (2 : ℝ)^(d-1)

def wishpool_target_prop : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    let a := Real.log (gkwF 2 d {0,1,2} / gkwF 2 d {1,2})
    c * (gkwN d / Real.sqrt d) ≤ a ∧ a ≤ C * (gkwN d / Real.sqrt d)

theorem gkwR_pos (d : ℕ) (hd : 1 ≤ d) : 0 < gkwF 2 d {1,2} := by sorry

theorem singleton_log_limit :
    Tendsto (fun d : ℕ =>
      Real.log (gkwF 2 d {0,1,2} / gkwF 2 d {1,2}) / (gkwN d / Real.sqrt d))
      atTop (𝓝 (2 * Real.sqrt (Real.sqrt 3 - 1))) := by sorry

theorem singleton_bounds : ∀ᶠ d : ℕ in atTop,
    let a := Real.log (gkwF 2 d {0,1,2} / gkwF 2 d {1,2})
    1 * (gkwN d / Real.sqrt d) ≤ a ∧ a ≤ 2 * (gkwN d / Real.sqrt d) := by sorry

theorem wishpool_solution : wishpool_target_prop := by sorry
