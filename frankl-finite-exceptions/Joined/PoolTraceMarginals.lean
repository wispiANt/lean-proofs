module

public import Joined.PoolStepLaw
public import Joined.TraceProjection

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- The transition weight associated with a binary draw. -/
noncomputable def bitTransition (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1-p

def poolMembership (o : PoolStepOutcome) : Bool := decide (o.2 ≠ 2)

private theorem step_total (p v u : ℝ) :
    (∑ o : PoolStepOutcome, poolStepMass p v u o) = 1 := by
  rw [Fintype.sum_prod_type_right]
  have he (j : PoolLevel) : (∑ b : Bool, poolStepMass p v u (b,j)) =
      intervalUpper v u j - intervalLower v u j := by
    rw [show (univ : Finset Bool) = {true,false} by decide]
    simpa using pool_step_level_mass p v u j
  rw [sum_congr rfl (fun j _ => he j)]
  norm_num only [Fin.sum_univ_succ, intervalUpper, intervalLower]
  norm_num

theorem pool_step_prescribed_projection (p v u : ℝ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (b : Bool) :
    (∑ o : PoolStepOutcome, if o.1 = b then poolStepMass p v u o else 0) =
      bitTransition p b := by
  rw [Fintype.sum_prod_type, show (univ : Finset Bool) = {true,false} by decide]
  cases b
  · have htotal := step_total p v u
    rw [Fintype.sum_prod_type, show (univ : Finset Bool) = {true,false} by decide] at htotal
    simp [pool_step_prescribed_marginal hp hp₁] at htotal
    simp [bitTransition]
    linarith
  · simp [bitTransition, pool_step_prescribed_marginal hp hp₁]

theorem pool_step_membership_projection (p v u : ℝ) (b : Bool) :
    (∑ o : PoolStepOutcome, if poolMembership o = b then poolStepMass p v u o else 0) =
      bitTransition u b := by
  rw [Fintype.sum_prod_type_right]
  have he (j : PoolLevel) : (∑ x : Bool, poolStepMass p v u (x,j)) =
      intervalUpper v u j - intervalLower v u j := by
    rw [show (univ : Finset Bool) = {true,false} by decide]
    simpa using pool_step_level_mass p v u j
  have hf (j : PoolLevel) :
      (∑ x : Bool, if poolMembership (x,j) = b then poolStepMass p v u (x,j) else 0) =
        if decide (j ≠ 2) = b then intervalUpper v u j - intervalLower v u j else 0 := by
    change (∑ x : Bool, if decide (j ≠ 2) = b then poolStepMass p v u (x,j) else 0) = _
    by_cases h : decide (j ≠ 2) = b
    · simp only [h, ite_true, he]
    · simp only [h, ite_false, sum_const_zero]
  rw [sum_congr rfl (fun j _ => hf j)]
  cases b <;> norm_num [Fin.sum_univ_succ, intervalUpper, intervalLower, bitTransition]

/-- The original-row and pool marginals depend only on their own
membership traces. The rule for selecting rows within the pool is arbitrary. -/
theorem pool_trace_marginals
    (p u : ∀ n, (Fin n → Bool) → ℝ) (v : ∀ n, (Fin n → PoolStepOutcome) → ℝ)
    (hp : ∀ n h, 0 ≤ p n h ∧ p n h ≤ 1) (n : ℕ) (g : Fin n → Bool) :
    let K (n : ℕ) (h : Fin n → PoolStepOutcome) :=
      poolStepMass (p n (Prod.fst ∘ h)) (v n h) (u n (poolMembership ∘ h))
    ((∑ h : Fin n → PoolStepOutcome, if Prod.fst ∘ h = g then finiteTraceMass K n h else 0) =
        finiteTraceMass (fun n h => bitTransition (p n h)) n g) ∧
      ((∑ h : Fin n → PoolStepOutcome, if poolMembership ∘ h = g then finiteTraceMass K n h else 0) =
        finiteTraceMass (fun n h => bitTransition (u n h)) n g) := by
  dsimp only
  exact ⟨trace_projection Prod.fst _ _ (fun n h y =>
      pool_step_prescribed_projection _ _ _ (hp n (Prod.fst ∘ h)).1 (hp n (Prod.fst ∘ h)).2 y) n g,
    trace_projection poolMembership _ _ (fun _ _ y => pool_step_membership_projection _ _ _ y) n g⟩

end WindowCompare
