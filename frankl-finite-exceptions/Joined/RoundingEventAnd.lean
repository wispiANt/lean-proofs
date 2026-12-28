module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

open Finset Filter
open scoped Topology BigOperators

namespace WindowRanks

open Classical in
/-- The conjunction of two events fails with probability at most
the sum of their failure probabilities. -/
theorem finite_rounding_event_and {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w : (i : ℕ) → Ω i → ℝ) (P Q : (i : ℕ) → Ω i → Prop)
    (hw : ∀ᶠ i in atTop, ∀ x, 0 ≤ w i x)
    (hP : Tendsto (fun i => ∑ x, if P i x then 0 else w i x) atTop (𝓝 0))
    (hQ : Tendsto (fun i => ∑ x, if Q i x then 0 else w i x) atTop (𝓝 0)) :
    Tendsto (fun i => ∑ x, @ite ℝ (P i x ∧ Q i x) (Classical.propDecidable _) 0 (w i x))
      atTop (𝓝 0) := by
  classical
  have h := hP.add hQ
  rw [add_zero] at h
  refine squeeze_zero' (hw.mono fun i hi => sum_nonneg fun x _ => ?_) ?_ h
  · split_ifs <;> first | exact le_rfl | exact hi x
  · filter_upwards [hw] with i hi
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hp : P i x <;> by_cases hq : Q i x <;> simp [hp,hq,hi x]

end WindowRanks
