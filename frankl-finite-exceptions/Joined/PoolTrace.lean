module

public import Mathlib.Data.Fin.Tuple.Basic
public import Joined.PoolStepLaw

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- Remaining counts before exposing a label, and whether the rule has
switched to a uniform selection conditional on the pool. -/
structure PoolCounts where
  original : ℕ
  selected : ℕ
  pool : ℕ
  switched : Bool

def PoolCounts.Valid (s : PoolCounts) (remaining : ℕ) : Prop :=
  s.original ≤ remaining ∧ s.selected ≤ s.pool ∧ s.pool ≤ remaining ∧
    (s.switched = false → s.original ≤ s.selected)

noncomputable def PoolCounts.switch (s : PoolCounts) (R : ℝ) : Bool :=
  s.switched || decide (Real.sqrt R * s.original > s.pool ∨ (s.pool : ℝ) < 2 * s.selected)

noncomputable def PoolCounts.selectionThreshold (s : PoolCounts) (R : ℝ) (remaining : ℕ)
    (p : ℝ) : ℝ :=
  let b := (s.selected : ℝ) / remaining
  if s.switch R then b else
    coupledPoolThreshold ((s.original : ℝ) / remaining) b ((s.pool : ℝ) / remaining) p

noncomputable def PoolCounts.transition (s : PoolCounts) (R : ℝ) (remaining : ℕ)
    (p : ℝ) : PoolStepOutcome → ℝ :=
  poolStepMass p (s.selectionThreshold R remaining p) ((s.pool : ℝ) / remaining)

noncomputable def PoolCounts.advance (s : PoolCounts) (R : ℝ) (o : PoolStepOutcome) : PoolCounts :=
  ⟨s.original - if o.1 then 1 else 0, s.selected - if o.2 = 0 then 1 else 0,
    s.pool - if o.2 ≠ 2 then 1 else 0, s.switch R⟩

theorem pool_selection_threshold_bounds {s : PoolCounts} {R : ℝ} {m : ℕ}
    (hs : s.Valid m) :
    0 ≤ s.selectionThreshold R m p ∧ s.selectionThreshold R m p ≤ (s.pool : ℝ) / m := by
  unfold PoolCounts.selectionThreshold
  split
  · exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hs.2.1) (by positivity)⟩
  · exact coupled_pool_threshold_bounds (by positivity)

theorem pool_trace_transition_is_law {s : PoolCounts} {R : ℝ} {m : ℕ}
    (hm : 0 < m) (hs : s.Valid m) (p : ℝ) :
    Window.IsFiniteLaw (univ : Finset PoolStepOutcome) (s.transition R m p) := by
  have h₁ := pool_selection_threshold_bounds (R := R) (p := p) hs
  have h₂ : (s.pool : ℝ) / m ≤ 1 :=
    (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast hs.2.2.1)
  exact pool_step_law h₁.1 h₁.2 h₂

/-- Probability of a finite sequence of pool outcomes when the next transition
may depend on all preceding outcomes. -/
noncomputable def poolTraceMass
    (K : ∀ n, (Fin n → PoolStepOutcome) → PoolStepOutcome → ℝ) :
    ∀ n, (Fin n → PoolStepOutcome) → ℝ
  | 0, _ => 1
  | n+1, history => poolTraceMass K n (Fin.init history) *
      K n (Fin.init history) (history (Fin.last n))

theorem pool_trace_is_law (K : ∀ n, (Fin n → PoolStepOutcome) → PoolStepOutcome → ℝ)
    (hK : ∀ n history, Window.IsFiniteLaw (univ : Finset PoolStepOutcome) (K n history))
    (n : ℕ) :
    Window.IsFiniteLaw (univ : Finset (Fin n → PoolStepOutcome)) (poolTraceMass K n) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => zero_le_one, ?_⟩
    simp [poolTraceMass]
  | succ n ih =>
    refine ⟨fun history _ => mul_nonneg (ih.1 _ (mem_univ _)) ((hK n _).1 _ (mem_univ _)), ?_⟩
    let e := (Equiv.prodComm (Fin n → PoolStepOutcome) PoolStepOutcome).trans
      (Fin.snocEquiv (fun _ : Fin (n+1) => PoolStepOutcome))
    have he (z : (Fin n → PoolStepOutcome) × PoolStepOutcome) :
        poolTraceMass K (n+1) (e z) = poolTraceMass K n z.1 * K n z.1 z.2 := by
      simp [e, poolTraceMass, Fin.snocEquiv]
    rw [← Equiv.sum_comp e, sum_congr rfl (fun z _ => he z), Fintype.sum_prod_type]
    have hs (history : Fin n → PoolStepOutcome) :
        (∑ o, poolTraceMass K n history * K n history o) = poolTraceMass K n history := by
      rw [← mul_sum, (hK n history).2, mul_one]
    rw [sum_congr rfl (fun history _ => hs history)]
    exact ih.2

end WindowCompare
