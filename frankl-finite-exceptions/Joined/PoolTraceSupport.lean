module

public import Joined.PoolTrace

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

private theorem positive_step_le_level {p v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (b : Bool) (j : PoolLevel) :
    poolStepMass p v u (b,j) ≤ intervalUpper v u j - intervalLower v u j := by
  rw [← pool_step_level_mass]
  cases b
  · exact le_add_of_nonneg_left (pool_step_mass_nonnegative hv hvu hu (true,j))
  · exact le_add_of_nonneg_right (pool_step_mass_nonnegative hv hvu hu (false,j))

private theorem pool_positive_row {p v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    {o : PoolStepOutcome} (ho : 0 < poolStepMass p v u o) (hy : o.2 = 0) :
    0 < v := by
  have h := ho.trans_le (positive_step_le_level hv hvu hu o.1 o.2)
  simpa [hy, intervalUpper, intervalLower] using h

private theorem pool_positive_pool_only {p v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    {o : PoolStepOutcome} (ho : 0 < poolStepMass p v u o) (hy : o.2 = 1) :
    v < u := by
  have h := ho.trans_le (positive_step_le_level hv hvu hu o.1 o.2)
  have hh : 0 < u - v := by simpa [hy, intervalUpper, intervalLower] using h
  linarith

private theorem pool_positive_outside {p v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    {o : PoolStepOutcome} (ho : 0 < poolStepMass p v u o) (hy : o.2 = 2) :
    u < 1 := by
  have h := ho.trans_le (positive_step_le_level hv hvu hu o.1 o.2)
  have hh : 0 < 1 - u := by simpa [hy, intervalUpper, intervalLower] using h
  linarith

private theorem pool_positive_prescribed {p v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) {o : PoolStepOutcome}
    (ho : 0 < poolStepMass p v u o) (hx : o.1 = true) : 0 < p := by
  have he : o = (true, o.2) := Prod.ext hx rfl
  rw [he] at ho
  have h := single_le_sum (f := fun j => poolStepMass p v u (true,j))
    (fun j _ => pool_step_mass_nonnegative hv hvu hu (true,j)) (mem_univ o.2)
  rw [pool_step_prescribed_marginal hp hp₁] at h
  exact ho.trans_le h

private theorem pool_positive_not_prescribed {p v u : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) {o : PoolStepOutcome}
    (ho : 0 < poolStepMass p v u o) (hx : o.1 = false) : p < 1 := by
  have he : o = (false, o.2) := Prod.ext hx rfl
  rw [he] at ho
  have hsum := (pool_step_law (p := p) hv hvu hu).2
  rw [Fintype.sum_prod_type, show (univ : Finset Bool) = {true,false} by decide] at hsum
  simp [pool_step_prescribed_marginal hp hp₁] at hsum
  have h := single_le_sum (f := fun j => poolStepMass p v u (false,j))
    (fun j _ => pool_step_mass_nonnegative hv hvu hu (false,j)) (mem_univ o.2)
  linarith

private theorem pool_row_implies_prescribed {p v u : ℝ} (hv : 0 ≤ v) (hpv : v ≤ p)
    {o : PoolStepOutcome} (ho : 0 < poolStepMass p v u o) (hy : o.2 = 0) :
    o.1 = true := by
  by_contra! h
  have he : o = (false, 0) := Prod.ext (Bool.eq_false_of_not_eq_true h) hy
  rw [he] at ho
  have h₀ : 0 ≤ p := hv.trans hpv
  norm_num [poolStepMass, intervalUpper, intervalLower, min_eq_left hpv, min_eq_right h₀] at ho
  exact not_lt_of_ge hpv ho

/-- Every transition of positive mass maintains the remaining-count invariants.
The hypotheses on `p` at counts zero and full count are the endpoint rules
for any law on fixed-size prescribed rows. -/
theorem pool_trace_advance_valid {s : PoolCounts} {R p : ℝ} {m : ℕ} (hm : 0 < m)
    (hs : s.Valid m) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hp₀ : s.original = 0 → p = 0) (hpm : s.original = m → p = 1)
    {o : PoolStepOutcome} (ho : 0 < s.transition R m p o) :
    (s.advance R o).Valid (m-1) ∧ (o.1 = true → 0 < s.original) := by
  let v := s.selectionThreshold R m p
  let u := (s.pool : ℝ) / m
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hU : u ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hs.2.2.1)
  obtain ⟨hv,hvu⟩ := pool_selection_threshold_bounds (R := R) (p := p) hs
  change 0 < poolStepMass p v u o at ho
  have hs' := hs
  change s.original ≤ m ∧ s.selected ≤ s.pool ∧ s.pool ≤ m ∧
    (s.switched = false → s.original ≤ s.selected) at hs'
  obtain ⟨hx,hy,hz,hxy⟩ := hs'
  refine And.intro ?_ ?_
  rotate_left
  · intro h
    have hpos := pool_positive_prescribed hv hvu hU hp hp₁ ho h
    by_contra! hz
    simp [hp₀ (Nat.eq_zero_of_le_zero hz)] at hpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · change s.original - (if o.1 then 1 else 0) ≤ m-1
    by_cases h : o.1 = true
    · simp [h, Nat.sub_le_sub_right hx]
    · have hfalse := Bool.eq_false_of_not_eq_true h
      have hh := pool_positive_not_prescribed hv hvu hU hp hp₁ ho hfalse
      have hn : s.original ≠ m := fun h => hh.ne (hpm h)
      simp [hfalse]
      omega
  · change s.selected - (if o.2 = 0 then 1 else 0) ≤ s.pool - (if o.2 ≠ 2 then 1 else 0)
    by_cases h : o.2 = 0
    · rw [ite_eq_left h, ite_eq_left (by simp [h] : o.2 ≠ 2)]
      exact Nat.sub_le_sub_right hy 1
    · by_cases hout : o.2 = 2
      · simpa [h, hout] using hy
      · have honly : o.2 = 1 := by
          have hz' := o.2.isLt
          apply Fin.ext
          have h0 : o.2.val ≠ 0 := fun h0 => h (Fin.ext h0)
          have h2 : o.2.val ≠ 2 := fun h2 => hout (Fin.ext h2)
          omega
        have hh := pool_positive_pool_only hv hvu hU ho honly
        have hne : s.selected ≠ s.pool := by
          intro he
          have hb : (s.selected : ℝ) / m = u := by rw [he]
          have hvu' : v = u := by
            by_cases hsw : s.switch R = true
            · change s.selectionThreshold R m p = u
              simpa [PoolCounts.selectionThreshold, hsw] using hb
            · have hn : ¬ s.switch R = true := hsw
              have hSwitch : ¬ ((s.pool : ℝ) < 2 * s.selected) := by
                intro hlt
                exact hn (by simp [PoolCounts.switch, hlt])
              have hzero : s.pool = 0 := by
                rw [he] at hSwitch
                exact_mod_cast (show (s.pool : ℝ) = 0 by
                  linarith [Nat.cast_nonneg (α := ℝ) s.pool])
              have hu₀ : u = 0 := by simp [u, hzero]
              exact le_antisymm hvu (by rw [hu₀]; exact hv)
          exact hh.ne hvu'
        rw [ite_eq_right h, ite_eq_left hout]
        omega
  · change s.pool - (if o.2 ≠ 2 then 1 else 0) ≤ m-1
    by_cases h : o.2 = 2
    · have hh := pool_positive_outside hv hvu hU ho h
      have hn : s.pool ≠ m := by
        intro hh'
        have : u = 1 := by simp [u, hh', hmR.ne']
        linarith
      simp [h]
      omega
    · simpa [h] using Nat.sub_le_sub_right hz 1
  · intro h
    change s.switch R = false at h
    have hsw : s.switched = false := by
      by_contra! he
      have he' := Bool.eq_true_of_not_eq_false he
      simp [PoolCounts.switch, he'] at h
    have hxy' := hxy hsw
    change s.original - (if o.1 then 1 else 0) ≤ s.selected - (if o.2 = 0 then 1 else 0)
    by_cases hy' : o.2 = 0
    · by_cases hx' : o.1 = true
      · simpa [hy', hx'] using Nat.sub_le_sub_right hxy' 1
      · have hne : s.original ≠ s.selected := by
          intro he
          have hpv : v ≤ p := by
            change s.selectionThreshold R m p ≤ p
            simp only [PoolCounts.selectionThreshold, h, Bool.false_eq_true, ite_false, he]
            exact coupled_pool_threshold_equal_counts hp
          exact hx' (pool_row_implies_prescribed hv hpv ho hy')
        simp [hy', hx']
        omega
    · rw [ite_eq_right hy', Nat.sub_zero]
      exact (Nat.sub_le _ _).trans hxy'

end WindowCompare
