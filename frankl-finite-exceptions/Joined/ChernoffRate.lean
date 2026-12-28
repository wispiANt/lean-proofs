module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section

universe u v w

namespace WindowSlices

private theorem rate_monotone {f d : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (d x) x) (h : ∀ x : ℝ, 0 ≤ x → 0 ≤ d x) :
    MonotoneOn f (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx₀ : 0 ≤ x := interior_subset hx
    rw [(hd x hx₀).deriv]
    exact h x hx₀

private theorem log_lower_derivative {u : ℝ} (hu : 0 ≤ u) :
    (3 / 2 : ℝ) * (1 - 9 / (u + 3) ^ 2) ≤ Real.log (1 + u) := by
  let f (x : ℝ) := Real.log (1 + x) - (3 / 2 : ℝ) * (1 - 9 / (x + 3) ^ 2)
  let d (x : ℝ) := 1 / (1 + x) - 27 / (x + 3) ^ 3
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (d x) x := by
    have h1 : (1 + x) ≠ 0 := by positivity
    have h3 : (x + 3) ≠ 0 := by positivity
    have hlog := (Real.hasDerivAt_log h1).comp x
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
    have hp := ((hasDerivAt_id x).add_const 3).pow 2
    have hr := ((((hasDerivAt_const x (9 : ℝ)).div hp (pow_ne_zero _ h3)).const_sub 1).const_mul (3 / 2 : ℝ))
    convert hlog.sub hr using 1
    · rfl
    · unfold d
      simp only [id_eq, Pi.pow_apply]
      field_simp; ring
  have hn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ d x := by
    unfold d
    rw [sub_nonneg]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [sq_nonneg x, mul_nonneg hx (sq_nonneg x)]
  have h := rate_monotone hd hn (Set.mem_Ici.mpr le_rfl) hu hu
  have hf : f 0 = 0 := by norm_num [f]
  rw [hf] at h
  exact sub_nonneg.mp h

/-- The Bennett upper-tail exponent dominates the Bernstein form in paper 2.1. -/
theorem bennett_upper_rate {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 + 2 * u / 3) ≤ (1 + u) * Real.log (1 + u) - u := by
  let f (x : ℝ) := (1 + x) * Real.log (1 + x) - x -
    (3 / 2 : ℝ) * (x - 3 + 9 / (x + 3))
  let d (x : ℝ) := Real.log (1 + x) - (3 / 2 : ℝ) * (1 - 9 / (x + 3) ^ 2)
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (d x) x := by
    have h1 : (1 + x) ≠ 0 := by positivity
    have h3 : (x + 3) ≠ 0 := by positivity
    have hplus := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    have hlog := (Real.hasDerivAt_log h1).comp x hplus
    have hr := (((hasDerivAt_id x).sub_const 3).add
      ((hasDerivAt_const x (9 : ℝ)).div ((hasDerivAt_id x).add_const 3) h3)).const_mul (3 / 2 : ℝ)
    convert ((hplus.mul hlog).sub (hasDerivAt_id x)).sub hr using 1
    · rfl
    · unfold d
      simp only [id_eq, Function.comp_apply, Pi.add_apply]
      field_simp; ring
  have hn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ d x := sub_nonneg.mpr (log_lower_derivative hx)
  have h := rate_monotone hd hn (Set.mem_Ici.mpr le_rfl) hu hu
  have hf : f 0 = 0 := by norm_num [f]
  rw [hf] at h
  have he : (3 / 2 : ℝ) * (u - 3 + 9 / (u + 3)) = u ^ 2 / (2 + 2 * u / 3) := by
    have h3 : 0 < u + 3 := by linarith
    have hden : 0 < 2 + 2 * u / 3 := by positivity
    field_simp; ring
  simpa only [f, he, sub_nonneg] using h

/-- Quadratic exponential bound used for the lower tail in paper 2.1. -/
theorem exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f (x : ℝ) := 1 - x + x ^ 2 / 2 - Real.exp (-x)
  let d (x : ℝ) := -1 + x + Real.exp (-x)
  have hd (x : ℝ) (_ : 0 ≤ x) : HasDerivAt f (d x) x := by
    have hid := hasDerivAt_id x
    have he := (Real.hasDerivAt_exp (-x)).comp x hid.neg
    convert (((hasDerivAt_const x (1 : ℝ)).sub hid).add ((hid.pow 2).div_const 2)).sub he using 1
    · rfl
    · unfold d
      simp only [id_eq]
      ring
  have hn (x : ℝ) (_ : 0 ≤ x) : 0 ≤ d x := by unfold d; linarith [Real.add_one_le_exp (-x)]
  have h := rate_monotone hd hn (Set.mem_Ici.mpr le_rfl) hu hu
  have hf : f 0 = 0 := by norm_num [f]
  rw [hf] at h
  exact sub_nonneg.mp h

/-- Exponential Markov parameter for the upper bound in §2.1. -/
theorem chernoff_parameter_upper {μ y : ℝ} (hμ : 0 < μ) (hy : 0 ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ μ * (Real.exp t - 1) - t * (μ + y) ≤
      -(y ^ 2 / (2 * μ + 2 * y / 3)) := by
  let u := y / μ
  let t := Real.log (1 + u)
  have hu : 0 ≤ u := by unfold u; positivity
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have he : Real.exp t = 1 + u := Real.exp_log (by linarith)
  have hrate := mul_le_mul_of_nonneg_left (bennett_upper_rate hu) hμ.le
  have hshape : μ * (u ^ 2 / (2 + 2 * u / 3)) = y ^ 2 / (2 * μ + 2 * y / 3) := by
    unfold u
    have hn : 0 < 2 * μ + 2 * y / 3 := by linarith
    field_simp
  have hu' : μ * u = y := by unfold u; field_simp
  rw [hshape] at hrate
  have htu : μ * ((1 + u) * Real.log (1 + u) - u) = t * (μ + y) - μ * u := by
    rw [show μ + y = μ * (1 + u) by linarith]
    unfold t
    ring
  rw [htu] at hrate
  refine ⟨t, ht, ?_⟩
  rw [he]
  linarith

/-- Exponential Markov parameter for the lower bound in §2.1. -/
theorem chernoff_parameter_lower {μ y : ℝ} (hμ : 0 < μ) (hy : 0 ≤ y) :
    ∃ t : ℝ, t ≤ 0 ∧ μ * (Real.exp t - 1) - t * (μ - y) ≤ -(y ^ 2 / (2 * μ)) := by
  let u := y / μ
  have hu : 0 ≤ u := by unfold u; positivity
  have he := mul_le_mul_of_nonneg_left (exp_neg_le_quadratic hu) hμ.le
  have hu' : μ * u = y := by unfold u; field_simp
  have hs : μ * u ^ 2 / 2 = y ^ 2 / (2 * μ) := by unfold u; field_simp
  have hs' : u * y = μ * u ^ 2 := by rw [← hu']; ring
  refine ⟨-u, neg_nonpos.mpr hu, ?_⟩
  linarith only [he, hu', hs, hs']

end WindowSlices
