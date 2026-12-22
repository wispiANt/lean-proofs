module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Upper integer gamma tails by integration by parts. -/
open Real MeasureTheory Filter Set Finset
open scoped Topology
noncomputable section
namespace FirstFailure

def tail (s : ℕ) (x : ℝ) := ∫ y in Ioi x, y^s * exp (-y)

def mass (s : ℕ) (x : ℝ) := exp (-x) * ∑ i ∈ range (s+1), x^i / i.factorial

theorem gammaInt (s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y => y^s * exp (-y)) (Ioi x) := by
  have h := Real.GammaIntegral_convergent (s := (s : ℝ)+1) (by positivity)
  simpa [mul_comm] using h.mono_set (Ioi_subset_Ioi hx)

theorem tail_step (s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    tail (s+1) x = x^(s+1) * exp (-x) + (s+1 : ℝ) * tail s x := by
  have e := integral_Ioi_mul_deriv_eq_deriv_mul
    (a := x) (u := fun y => y^(s+1)) (u' := fun y => (s+1 : ℝ)*y^s)
    (v := fun y => -exp (-y)) (v' := fun y => exp (-y))
    (a' := x^(s+1) * -exp (-x)) (b' := 0)
    (fun y _ => by simpa using hasDerivAt_pow (s+1) y)
    (fun y _ => by simpa [Pi.neg_def] using (hasDerivAt_id' y).neg.exp.neg)
    (gammaInt (s+1) hx)
    (by simpa [IntegrableOn, Pi.mul_def, mul_assoc] using ((gammaInt s hx).const_mul (s+1 : ℝ)).neg)
    (by exact Continuous.continuousWithinAt (by fun_prop))
    (by simpa [Pi.mul_def] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero (s+1)).neg)
  simp only [mul_neg, mul_assoc, integral_neg, integral_const_mul] at e
  unfold tail
  rw [e]
  ring

theorem tail_mass (s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    tail s x = s.factorial * mass s x := by
  induction s with
  | zero =>
    simp only [tail, mass, pow_zero, one_mul, integral_exp_neg_Ioi]
    simp
  | succ s ih =>
    rw [tail_step s hx, ih]
    unfold mass
    rw [sum_range_succ _ (s+1), Nat.factorial_succ]
    push_cast
    have hp : (0 : ℝ) < s.factorial := by positivity
    generalize ∑ i ∈ range (s+1), x^i / (i.factorial : ℝ) = z
    field_simp
    ring

end FirstFailure
