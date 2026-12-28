module

public import Joined.PoolEntropyStep
public import Joined.PoolStepLaw

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- Keep the conditional law of the prescribed bit given the pool outcome,
and replace the pool outcome's marginal by the uniform-reference rates. -/
noncomputable def poolStepReference (p v u b : ℝ) (o : PoolStepOutcome) : ℝ :=
  let s := intervalUpper v u o.2 - intervalLower v u o.2
  let t := intervalUpper b u o.2 - intervalLower b u o.2
  t * (if s = 0 then (if o.1 then 0 else 1) else poolStepMass p v u o / s)

theorem pool_step_reference_level (p v u b : ℝ) (j : PoolLevel) :
    poolStepReference p v u b (true,j) + poolStepReference p v u b (false,j) =
      intervalUpper b u j - intervalLower b u j := by
  let s := intervalUpper v u j - intervalLower v u j
  let t := intervalUpper b u j - intervalLower b u j
  change t * (if s = 0 then (if true then 0 else 1) else poolStepMass p v u (true,j) / s) +
    t * (if s = 0 then (if false then 0 else 1) else poolStepMass p v u (false,j) / s) = t
  by_cases hs : s = 0
  · simp [hs]
  · simp only [ite_eq_right hs, ← mul_add, ← add_div, pool_step_level_mass]
    change t * (s/s) = t
    rw [div_self hs, mul_one]

theorem pool_step_reference_entropy (p v u b : ℝ)
    (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1) (hb : 0 < b) (hbu : b < u) :
    relativeEntropy (univ : Finset PoolStepOutcome) (poolStepMass p v u) (poolStepReference p v u b) =
      poolDivergence v b + poolDivergence (u-v) (u-b) := by
  unfold relativeEntropy
  rw [Fintype.sum_prod_type_right]
  have he (j : PoolLevel) :
      (∑ x : Bool, poolStepMass p v u (x,j) *
        Real.log (poolStepMass p v u (x,j) / poolStepReference p v u b (x,j))) =
        (intervalUpper v u j - intervalLower v u j) *
          Real.log ((intervalUpper v u j - intervalLower v u j) /
            (intervalUpper b u j - intervalLower b u j)) := by
    let s := intervalUpper v u j - intervalLower v u j
    let t := intervalUpper b u j - intervalLower b u j
    have hmono (x : Bool) : poolStepMass p v u (x,j) ≤ s := by
      change _ ≤ intervalUpper v u j - intervalLower v u j
      rw [← pool_step_level_mass]
      cases x
      · exact le_add_of_nonneg_left (pool_step_mass_nonnegative hv hvu hu (true,j))
      · exact le_add_of_nonneg_right (pool_step_mass_nonnegative hv hvu hu (false,j))
    have he (x : Bool) : poolStepMass p v u (x,j) *
          Real.log (poolStepMass p v u (x,j) / poolStepReference p v u b (x,j)) =
        poolStepMass p v u (x,j) * Real.log (s/t) := by
      rcases (pool_step_mass_nonnegative (p := p) hv hvu hu (x,j)).eq_or_lt with hh | hh
      · simp [← hh]
      have hs : 0 < s := hh.trans_le (hmono x)
      have ht : 0 < t := by
        fin_cases j
        · simpa [t, intervalUpper, intervalLower] using hb
        · simpa [t, intervalUpper, intervalLower] using sub_pos.mpr hbu
        · have hh' : 0 < 1-u := by
            have e : s = 1-u := by simp [s, intervalUpper, intervalLower]
            linarith
          simpa [t, intervalUpper, intervalLower] using hh'
      change _ * Real.log (_ / (t * (if s = 0 then _ else _))) = _
      rw [ite_eq_right hs.ne']
      congr 2
      field_simp
      rfl
    rw [sum_congr rfl (fun x _ => he x), ← sum_mul,
      show (univ : Finset Bool) = {true,false} by decide]
    simp [pool_step_level_mass, s, t]
  rw [sum_congr rfl (fun j _ => he j)]
  simp [Fin.sum_univ_succ, intervalUpper, intervalLower, poolDivergence, Real.log_div_self]
  ring

/-- Before the switch the reference joint transition spends at most five
times the prescribed row's binary entropy budget. -/
theorem pool_preswitch_entropy_budget {a b u p : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hab : a ≤ b) (hb : b ≤ u/2) (hu : u ≤ 1) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    let v := coupledPoolThreshold a b u p
    relativeEntropy (univ : Finset PoolStepOutcome) (poolStepMass p v u)
      (poolStepReference p v u b) ≤ 5 * (poolDivergence p a + poolDivergence (1-p) (1-a)) := by
  let v := coupledPoolThreshold a b u p
  have hb₀ := ha.trans_le hab
  have hub : b < u := by linarith
  obtain ⟨hv,hvu⟩ := coupled_pool_threshold_bounds (a := a) (b := b) (p := p)
    (show 0 ≤ u by linarith)
  change relativeEntropy univ (poolStepMass p v u) (poolStepReference p v u b) ≤ _
  rw [pool_step_reference_entropy p v u b hv hvu hu hb₀ hub]
  exact pool_threshold_step_cost ha ha₁ hab hb hp hp₁

end WindowCompare
