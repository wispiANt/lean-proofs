module

public import Mathlib.Analysis.Complex.Exponential
public import Joined.PoissonVariation

@[expose] public section

/-! Uniform first variation under removal of a Poisson component (§5.1). -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Diffuse

/-- The addition estimate as a uniform linear expansion in intensity. -/
theorem poisson_one_jump_linear_error (r : ℝ≥0) (hr : (r : ℝ) ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    |(∫ n, f n ∂poissonMeasure r) - f 0 - (r : ℝ) * (f 1 - f 0)| ≤
      3 * (r : ℝ)^2 := by
  let p : ℝ := r
  let F := ∫ n, f n ∂poissonMeasure r
  let G := Real.exp (-p) * (f 0 + p * f 1)
  have hrem := poisson_one_jump_remainder r f hf
  change 0 ≤ F-G ∧ F-G ≤ p^2/2 at hrem
  have hrect : |F-G| = (F-G) := abs_of_nonneg hrem.1
  have hrect' : |F-G| ≤ p^2/2 := by rw [hrect]; exact hrem.2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have h1 : |Real.exp (-p) - 1 + p| ≤ p^2 := by
    have h := Real.abs_exp_sub_one_sub_id_le
      (show |-p| ≤ 1 by rw [abs_neg, abs_of_nonneg hp]; exact hr)
    simpa only [neg_sq, sub_neg_eq_add] using h
  have h2 : |Real.exp (-p) - 1| ≤ p := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp)))]
    linarith [Real.add_one_le_exp (-p)]
  have h₀ := hf 0
  have h₁ := hf 1
  have he : G - f 0 - p * (f 1-f 0) =
      f 0 * (Real.exp (-p)-1+p) + (p * f 1) * (Real.exp (-p)-1) := by
    dsimp [G]
    ring
  have hG : |G - f 0 - p * (f 1-f 0)| ≤ 2*p^2 := by
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg h₀.1,abs_of_nonneg (mul_nonneg hp h₁.1)]
    have hb₀ := mul_le_mul h₀.2 h1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hb₁ := mul_le_mul (mul_le_of_le_one_right hp h₁.2) h2 (abs_nonneg _) hp
    nlinarith
  change |F - f 0 - p * (f 1-f 0)| ≤ 3 * p^2
  rw [show F - f 0 - p*(f 1-f 0) = (F-G) + (G - f 0 - p*(f 1-f 0)) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Inverting the addition equation gives the signed variation for a
removed jump, with a quadratic remainder uniform in the threshold. -/
theorem poisson_one_jump_removal_error (r : ℝ≥0) (hr : (r : ℝ) ≤ 1)
    (w b : ℝ) (F G : ℝ → ℝ) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (hconv : ∀ x, F x = ∫ n, G (x - (n : ℝ) * w) ∂poissonMeasure r) :
    |G b - F b + (r : ℝ) * (F (b-w) - F b)| ≤ 11 * (r : ℝ)^2 := by
  let p : ℝ := r
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hlin (x : ℝ) : |F x - G x - p*(G (x-w)-G x)| ≤ 3*p^2 := by
    rw [hconv]
    simpa [p] using poisson_one_jump_linear_error r hr
      (fun n => G (x - (n : ℝ) * w)) (fun n => hG _)
  have hnear (x : ℝ) : |F x - G x| ≤ 4*p := by
    have hG' : |G (x-w)-G x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hG x).2,(hG (x-w)).1], by linarith [(hG x).1,(hG (x-w)).2]⟩
    have hl := hlin x
    have hprod : |p*(G (x-w)-G x)| ≤ p := by
      rw [abs_mul, abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp hG'
    have hsum := abs_add_le (F x-G x-p*(G (x-w)-G x)) (p*(G (x-w)-G x))
    rw [sub_add_cancel] at hsum
    have hpr := mul_le_mul_of_nonneg_left (show p ≤ 1 from hr) hp
    nlinarith
  have hdiff : |(F (b-w)-G (b-w))-(F b-G b)| ≤ 8*p :=
    (abs_sub _ _).trans (by linarith [hnear b,hnear (b-w)])
  have hprod : |p*((F (b-w)-G (b-w))-(F b-G b))| ≤ 8*p^2 := by
    rw [abs_mul, abs_of_nonneg hp]
    nlinarith [mul_le_mul_of_nonneg_left hdiff hp]
  change |G b - F b + p * (F (b-w) - F b)| ≤ 11 * p^2
  rw [show G b-F b+p*(F (b-w)-F b) =
      -(F b-G b-p*(G (b-w)-G b))+p*((F (b-w)-G (b-w))-(F b-G b)) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hlin b])

end Diffuse
