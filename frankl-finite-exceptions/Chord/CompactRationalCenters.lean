module

public import Chord.PackedCompactLowerEBoxData

@[expose] public section

/-! Validate rounded center data for the compact Taylor boxes using
rational inequalities and the analytic Taylor remainder. -/

namespace Chord.AnalyticKernel

open Chord

def rationalExpCenter (n : ℕ) (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (n+1), (-z)^j/(j.factorial : ℚ)

def rationalMomentCenter (k n : ℕ) (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (n+1), (-z)^j/((j.factorial : ℚ)*(k+j+1 : ℕ))

theorem exp_center_error_of_rational (n : ℕ) {z c e : ℚ} (hz : 0 ≤ z)
    (h : z^(n+1)/(n+1).factorial+|rationalExpCenter n z-c| ≤ e) :
    |Real.exp (-(z : ℝ))-(c : ℝ)| ≤ (e : ℝ) := by
  have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have ht := exp_taylor_error_of_nonpos n (x₀ := (0 : ℝ)) (x := -(z : ℝ)) le_rfl
    (neg_nonpos.mpr hz')
  rw [Real.exp_zero,one_mul,sub_zero,abs_neg,abs_of_nonneg hz'] at ht
  have he : (rationalExpCenter n z : ℝ) = expTaylor n (-(z : ℝ)) := by
    unfold rationalExpCenter expTaylor
    push_cast
    rfl
  rw [← he] at ht
  apply (abs_sub_le _ (rationalExpCenter n z : ℝ) _).trans
  apply (add_le_add ht le_rfl).trans
  exact_mod_cast h

theorem moment_center_error_of_rational (k n : ℕ) {z c e : ℚ} (hz : 0 ≤ z)
    (h : z^(n+1)/(((n+1).factorial : ℚ)*(k+n+2 : ℕ))+|rationalMomentCenter k n z-c| ≤ e) :
    |dampedMoment k (z : ℝ)-(c : ℝ)| ≤ (e : ℝ) := by
  have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have ht := centerMomentCoefficient_error k n hz'
  have he : (rationalMomentCenter k n z : ℝ) = centerMomentCoefficient k n (z : ℝ) := by
    unfold rationalMomentCenter centerMomentCoefficient
    push_cast
    simp only [div_div]
  rw [← he] at ht
  apply (abs_sub_le _ (rationalMomentCenter k n z : ℝ) _).trans
  apply (add_le_add ht le_rfl).trans
  exact_mod_cast h

end Chord.AnalyticKernel
