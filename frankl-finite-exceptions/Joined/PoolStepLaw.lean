module

public import Joined.EntropySampling
public import Joined.PoolThreshold

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- The three possible pool outcomes are membership in the selected row,
membership only in the pool, and membership in neither. -/
abbrev PoolLevel := Fin 3

abbrev PoolStepOutcome := Bool × PoolLevel

def intervalLower (v u : ℝ) (j : PoolLevel) : ℝ :=
  if j = 0 then 0 else if j = 1 then v else u

def intervalUpper (v u : ℝ) (j : PoolLevel) : ℝ :=
  if j = 0 then v else if j = 1 then u else 1

/-- Lengths of the intervals cut out by the three thresholds
`p`, `v` and `u`. The bit records membership in the prescribed row. -/
noncomputable def poolStepMass (p v u : ℝ) (s : PoolStepOutcome) : ℝ :=
  let lo := intervalLower v u s.2
  let hi := intervalUpper v u s.2
  let yes := min p hi - min p lo
  if s.1 then yes else hi - lo - yes

private theorem sum_PoolLevel (f : PoolLevel → ℝ) :
    (∑ j, f j) = f 0 + f 1 + f 2 := by
  change (∑ j : Fin 3, f j) = f 0 + f 1 + f 2
  simp [Fin.sum_univ_succ, add_assoc]

theorem pool_step_mass_nonnegative {p v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (s : PoolStepOutcome) : 0 ≤ poolStepMass p v u s := by
  let lo := intervalLower v u s.2
  let hi := intervalUpper v u s.2
  have hlo : lo ≤ hi := by
    have h (j : PoolLevel) : intervalLower v u j ≤ intervalUpper v u j := by
      fin_cases j <;> norm_num [intervalLower, intervalUpper] <;> assumption
    exact h _
  by_cases h : s.1 = true
  · change 0 ≤ if s.1 = true then min p hi - min p lo else hi - lo - (min p hi - min p lo)
    rw [ite_eq_left h]
    exact sub_nonneg.mpr (min_le_min_left p hlo)
  · have he : poolStepMass p v u s = hi - lo - (min p hi - min p lo) := ite_eq_right h
    rw [he]
    by_cases hp : p ≤ lo
    · rw [min_eq_left hp, min_eq_left (hp.trans hlo)]
      linarith
    · by_cases hh : p ≤ hi
      · rw [min_eq_right (le_of_not_ge hp), min_eq_left hh]
        linarith
      · rw [min_eq_right (hlo.trans (le_of_not_ge hh)), min_eq_right (le_of_not_ge hh)]
        ring_nf
        exact le_rfl

theorem pool_step_level_mass (p v u : ℝ) (j : PoolLevel) :
    poolStepMass p v u (true,j) + poolStepMass p v u (false,j) =
      intervalUpper v u j - intervalLower v u j := by
  simp only [poolStepMass, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem pool_step_law {p v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1) :
    Window.IsFiniteLaw (univ : Finset PoolStepOutcome) (poolStepMass p v u) := by
  refine ⟨fun s _ => pool_step_mass_nonnegative hv hvu hu s, ?_⟩
  rw [Fintype.sum_prod_type_right]
  have he (j : PoolLevel) : (∑ b : Bool, poolStepMass p v u (b,j)) =
      intervalUpper v u j - intervalLower v u j := by
    rw [show (univ : Finset Bool) = {true,false} by decide]
    simpa using pool_step_level_mass p v u j
  rw [sum_congr rfl (fun j _ => he j), sum_PoolLevel]
  norm_num [intervalUpper, intervalLower]

theorem pool_step_prescribed_marginal {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (v u : ℝ) :
    (∑ j : PoolLevel, poolStepMass p v u (true,j)) = p := by
  rw [sum_PoolLevel]
  norm_num [poolStepMass, intervalUpper, intervalLower, min_eq_right hp, min_eq_left hp₁]

theorem pool_step_selected_marginal (p v u : ℝ) :
    poolStepMass p v u (true,0) + poolStepMass p v u (false,0) = v := by
  simpa [intervalUpper, intervalLower] using pool_step_level_mass p v u 0

theorem pool_step_pool_marginal (p v u : ℝ) :
    (poolStepMass p v u (true,0) + poolStepMass p v u (false,0)) +
      (poolStepMass p v u (true,1) + poolStepMass p v u (false,1)) = u := by
  rw [pool_step_selected_marginal, pool_step_level_mass]
  simp [intervalUpper, intervalLower]

theorem pool_step_miss_mass {p : ℝ} (hp₁ : p ≤ 1) (v u : ℝ) :
    poolStepMass p v u (true,1) + poolStepMass p v u (true,2) =
      max 0 (p-v) := by
  norm_num [poolStepMass, intervalUpper, intervalLower, min_eq_left hp₁]
  by_cases hp : p ≤ v
  · rw [min_eq_left hp, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_ge hp), max_eq_right (by linarith [lt_of_not_ge hp])]

end WindowCompare
