module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

namespace Window.Pairs
noncomputable section

/-- A pointwise, variance-uniform derivative envelope for a Gaussian
factor in §32.3. The two fixed rates bound its quadratic coefficient. -/
theorem gaussian_factor_derivative_bound
    (a₀ a₁ a : ℝ) (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (ha₁ : a ≤ a₁)
    (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun x : ℝ => Real.exp (-(a * x^2))) t‖ ≤
      n.factorial * Real.exp (-(a₀ * t^2)) * (1 + 2*a₁*(1+|t|))^n := by
  let f (x : ℝ) := (-a) * x^2
  let D := 1 + 2*a₁*(1+|t|)
  have ha' : 0 ≤ a := ha₀.trans ha
  have ha₁' : 0 ≤ a₁ := ha'.trans ha₁
  have hD₁ : 1 ≤ D := by
    dsimp [D]
    linarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha₁')
      (show 0 ≤ 1+|t| by positivity)]
  have hf : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have h1 (j : ℕ) (_ : j ≤ n) :
      ‖iteratedFDeriv ℝ j Real.exp (f t)‖ ≤ Real.exp (-(a₀*t^2)) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have h := iteratedDeriv_exp_const_mul j 1
    simp only [one_mul, one_pow] at h
    rw [h, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    simpa only [f, neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right ha (sq_nonneg t))
  have h2 (j : ℕ) (hj : 1 ≤ j) (_ : j ≤ n) :
      ‖iteratedFDeriv ℝ j f t‖ ≤ D^j := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    change |iteratedDeriv j (fun x : ℝ => (-a) * x^2) t| ≤ D^j
    have hp : ContDiff ℝ ⊤ (fun x : ℝ => x^2) := by fun_prop
    rw [iteratedDeriv_const_mul (-a) (hp.of_le (by simp)).contDiffAt, iteratedDeriv_pow]
    have hjD : D ≤ D^j := by
      nth_rewrite 1 [← pow_one D]
      exact pow_le_pow_right₀ hD₁ hj
    refine le_trans ?_ hjD
    have haux (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 + |t|) : |(-a)*2*x| ≤ D := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha', abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg hx]
      dsimp [D]
      have h := mul_le_mul (show a*2 ≤ a₁*2 by linarith) hx' hx (by positivity)
      linarith
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · norm_num
      rw [abs_of_nonneg ha']
      dsimp [D]
      have h := mul_le_mul (show a*2 ≤ a₁*2 by linarith) (show |t| ≤ 1+|t| by linarith)
        (abs_nonneg _) (by positivity)
      linarith
    rcases Nat.eq_or_lt_of_le (show 2 ≤ j by omega) with rfl | hj''
    · simpa using haux 1 (by norm_num) (by linarith [abs_nonneg t])
    · rw [Nat.descFactorial_of_lt hj'']
      simp
      linarith
  simpa only [Function.comp_def, f, neg_mul] using
    norm_iteratedFDeriv_comp_le Real.contDiff_exp hf (by simp) t h1 h2

end
end Window.Pairs
