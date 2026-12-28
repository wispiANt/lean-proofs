module

public import Chord.CompoundPoissonExponential
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! The rare-jump Laplace calculation extends to exponential moments
of either sign, with a linear integrable majorant for the intensity
integrand. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord

theorem exp_linear_defect_integrable {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Icc (0 : ℝ) 1)
    (t : ℝ) : Integrable (fun w => Real.exp (t*w)-1) ν := by
  let C := |t| *Real.exp |t|
  apply (hν.const_mul C).mono (by fun_prop)
  filter_upwards [hs] with w hw
  have hD (x : ℝ) (_ : x ∈ Icc (0 : ℝ) w) :
      HasDerivWithinAt (fun y => Real.exp (t*y)) (t*Real.exp (t*x)) (Icc 0 w) x := by
    have hd := ((hasDerivAt_id x).const_mul t).exp
    simpa only [id_eq,mul_one,mul_comm] using hd.hasDerivWithinAt (s := Icc (0 : ℝ) w)
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) w) : ‖t*Real.exp (t*x)‖ ≤ C := by
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (abs_nonneg t)
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) hx.1).trans
      (by simpa using mul_le_mul_of_nonneg_left (hx.2.trans hw.2) (abs_nonneg t))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hD (fun x hx => hb x (Ico_subset_Icc_self hx)) w ⟨hw.1,le_rfl⟩
  rw [Real.norm_of_nonneg (mul_nonneg (by dsimp [C]; positivity) hw.1)]
  simpa only [mul_zero,Real.exp_zero,sub_zero,Real.norm_of_nonneg hw.1] using h

theorem rareJump_exponential {ν : Measure ℝ} [IsFiniteMeasure ν] {p : ℝ}
    (hp : 0 ≤ p) (hm : p*ν.real univ ≤ 1) (hs : ∀ᵐ w ∂ν, w ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (∫ w, Real.exp (t*w) ∂rareJump ν p) = 1+p*∫ w, Real.exp (t*w)-1 ∂ν := by
  have hI : Integrable (fun w : ℝ => Real.exp (t*w)) ν := by
    apply (integrable_const (Real.exp |t|)).mono_nonneg (by fun_prop)
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    filter_upwards [hs] with w hw
    apply Real.exp_le_exp.mpr
    calc
      t*w ≤ |t| *w := mul_le_mul_of_nonneg_right (le_abs_self _) hw.1
      _ ≤ |t| := by simpa using mul_le_mul_of_nonneg_left hw.2 (abs_nonneg t)
  rw [rareJump_integral hp hm hI,integral_sub hI (integrable_const _),integral_const]
  simp only [mul_zero,Real.exp_zero,mul_one,smul_eq_mul]
  ring

open PoissonApproximation IntensityApproximation

theorem approx_integrable_exponential {c : ℝ} (hc : 0 ≤ c) {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (t : ℝ) (n : ℕ) : Integrable (fun y => Real.exp (t*y)) (approx c ν n) := by
  let := trialLaw_prob hc hν n
  have hI : Integrable (fun y : ℝ => Real.exp (t*y)) (trialLaw c ν n) := by
    apply (integrable_const (Real.exp |t|)).mono_nonneg (by fun_prop)
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))
    filter_upwards [trialLaw_support c hs n] with w hw
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self t) hw.1).trans
      (by simpa using mul_le_mul_of_nonneg_left hw.2 (abs_nonneg t)))
  simpa only [approx,neg_neg] using iidSumLaw_integrable_exponential
    (trials c (complete ν n) n) (trialLaw c ν n) (-t) (by simpa only [neg_neg] using hI)

theorem exponential_approx_tendsto {c : ℝ} (hc : 0 ≤ c) {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (t : ℝ) :
    Tendsto (fun n => ∫ x, Real.exp (t*x) ∂approx c ν n) atTop
      (𝓝 (Real.exp (c*∫ w, Real.exp (t*w)-1 ∂ν))) := by
  let (n : ℕ) := trialLaw_prob hc hν n
  have h (n : ℕ) : (∫ x, Real.exp (t*x) ∂approx c ν n) =
      (1+(c*∫ w, Real.exp (t*w)-1 ∂complete ν n)/(trials c (complete ν n) n : ℝ)) ^
        trials c (complete ν n) n := by
    have := complete_finite hν n
    rw [show (∫ x, Real.exp (t*x) ∂approx c ν n) = laplace (approx c ν n) (-t) by
      simp only [laplace,neg_neg]]
    unfold approx
    rw [iidSumLaw_laplace]
    unfold laplace trialLaw
    rw [neg_neg,rareJump_exponential (div_nonneg hc (Nat.cast_nonneg _)) (trial_mass_le c _ n)
      (complete_support hs n),div_mul_eq_mul_div]
  simp only [h]
  exact tendsto_one_add_div_pow_exp_varying (tendsto_trials c (complete ν))
    ((tendsto_integral_complete (hs.mono fun _ h => h.1) hν
      (exp_linear_defect_integrable hν (hs.mono fun _ h => ⟨h.1.le,h.2⟩) t)).const_mul c)

end Chord
