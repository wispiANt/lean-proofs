module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
open Real MeasureTheory
noncomputable section
namespace Critical.Gap

/-- Survival function of the normalized distance in the gap, at nonnegative x. -/
def survival (u x : ℝ) := (max (1-x) 0) ^ u

theorem survival_strictAnti {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAnti (fun u => survival u x) := by
  intro a b h
  have h₀ := sub_pos.mpr hx.2
  unfold survival
  rw [max_eq_left h₀.le]
  exact rpow_lt_rpow_of_exponent_gt h₀ (sub_lt_self _ hx.1) h

/-- First replacement in Lemma 4, including cutoffs beyond the support. -/
theorem survival_lt_exp {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    survival u x < exp (-u*x) := by
  unfold survival
  rcases lt_or_ge x 1 with h | h
  · have h₀ := sub_pos.mpr h
    rw [max_eq_left h₀.le, rpow_def_of_pos h₀, exp_lt_exp]
    have hlog := log_lt_sub_one_of_pos h₀ (sub_lt_self 1 hx).ne
    nlinarith [mul_lt_mul_of_pos_right hlog hu]
  · rw [max_eq_right (sub_nonpos.mpr h), zero_rpow hu.ne']
    exact exp_pos _

/-- Integrate the negative derivative of exp(-cx)(1-x)^(u+1).
This gives the weighted survival comparison without locating a crossing. -/
theorem weighted_survival {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    1 ≤ (u+1+c) * ∫ x : ℝ in 0..1, exp (-c*x) * (1-x)^u := by
  let f := fun x : ℝ => exp (-c*x) * (1-x)^u
  let g := fun x : ℝ => (u+1+c*(1-x)) * f x
  have hf : Continuous f := by
    exact (by fun_prop : Continuous (fun x : ℝ => exp (-c*x))).mul
      ((continuous_const.sub continuous_id').rpow_const (fun _ => .inr hu.le))
  have hg : Continuous g := (by fun_prop : Continuous (fun x : ℝ => u+1+c*(1-x))).mul hf
  have hder (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun y => -(exp (-c*y) * (1-y)^(u+1))) (g x) x := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h₁ := ((hasDerivAt_id' x).const_mul (-c)).exp
    have h₂ := ((hasDerivAt_id' x).const_sub 1).rpow_const (p := u+1) (.inr (by linarith))
    convert (h₁.mul h₂).neg using 1
    dsimp [g, f]
    rw [add_sub_cancel_right, rpow_add_one' (sub_nonneg.mpr hx.2) (show u+1 ≠ 0 by linarith)]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hg.intervalIntegrable 0 1)
  simp [zero_rpow (show u+1 ≠ 0 by linarith)] at he
  apply he.ge.trans
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable 0 1)
    (((continuous_const (y := u+1+c)).mul hf).intervalIntegrable 0 1)
  intro x hx
  have h₀ := sub_nonneg.mpr hx.2
  exact mul_le_mul_of_nonneg_right (by nlinarith [hx.1] : u+1+c*(1-x) ≤ u+1+c)
    (show 0 ≤ f x by unfold f; positivity)

/-- Second exponential replacement in survival-integral form. -/
theorem laplace_bound {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    1 - c * (∫ x : ℝ in 0..1, exp (-c*x) * (1-x)^u) ≤ (u+1)/(u+1+c) := by
  apply (le_div_iff₀ (by positivity : 0 < u+1+c)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (weighted_survival hu hc) hc.le]

end Critical.Gap
