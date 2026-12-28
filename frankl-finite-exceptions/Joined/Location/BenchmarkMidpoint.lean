module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Location

open MeasureTheory Set Finset

/-- Midpoint comparison for a single cell. The first-order Taylor term
integrates to zero on the symmetric interval. -/
theorem benchmark_midpoint_cell (f : ℝ → ℝ) (hf : Continuous f)
    (c h M u : ℝ) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hrem : ∀ t ∈ Icc (c - h / 2) (c + h / 2),
      |f t - (f c + u * (t - c))| ≤ M * (t - c)^2) :
    |(∫ t in (c - h / 2)..(c + h / 2), f t) - h * f c| ≤ M * h^3 / 4 := by
  let a := c - h / 2
  let b := c + h / 2
  let g (t : ℝ) := f c + u * (t - c)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hlen : b - a = h := by dsimp [a, b]; ring
  have hcont : Continuous g := by dsimp [g]; fun_prop
  have hInt : (∫ t in a..b, g t) = h * f c := by
    unfold g
    have h₁ : Continuous (fun _ : ℝ => f c) := continuous_const
    have h₂ : Continuous (fun t : ℝ => u * (t - c)) := by fun_prop
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable a b) (h₂.intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (f := fun x : ℝ => x) (g := fun _ => c)
        (continuous_id.intervalIntegrable a b) (continuous_const.intervalIntegrable a b),
      integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, hlen]
    dsimp [a, b]
    ring
  have hb (t : ℝ) (ht : t ∈ uIoc a b) : ‖f t - g t‖ ≤ M * (h/2)^2 := by
    rw [uIoc_of_le hab] at ht
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    have hd : |t - c| ≤ h/2 := abs_le.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    have hsq : (t - c)^2 ≤ (h / 2)^2 := by
      rw [← sq_abs (t - c)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hd
    rw [Real.norm_eq_abs]
    exact (hrem t ht').trans (mul_le_mul_of_nonneg_left hsq hM)
  change |(∫ t in a..b, f t) - h * f c| ≤ _
  rw [← hInt, ← intervalIntegral.integral_sub (hf.intervalIntegrable a b) (hcont.intervalIntegrable a b),
    ← Real.norm_eq_abs]
  calc
    _ ≤ M * (h/2)^2 * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ = _ := by rw [hlen, abs_of_nonneg hh]; ring

/-- The uniform midpoint error on a consecutive band, using one Taylor
bound on all cells. -/
theorem benchmark_midpoint_band (f : ℝ → ℝ) (hf : Continuous f)
    (a h M : ℝ) (N : ℕ) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (u : ℕ → ℝ)
    (hrem : ∀ i < N,
      let c := a + ((i : ℝ) + 1/2) * h
      ∀ t ∈ Icc (c - h/2) (c + h/2), |f t - (f c + u i * (t - c))| ≤ M * (t - c)^2) :
    |(∫ t in a..(a + (N : ℝ) * h), f t) -
      ∑ i ∈ range N, h * f (a + ((i : ℝ) + 1/2) * h)| ≤ N * (M * h^3 / 4) := by
  let c (i : ℕ) := a + ((i : ℝ) + 1/2) * h
  let b (i : ℕ) := a + (i : ℝ) * h
  have hsum (n : ℕ) : (∫ t in a..b n, f t) = ∑ i ∈ range n, ∫ t in b i..b (i+1), f t := by
    induction n with
    | zero => simp [b]
    | succ n ih =>
      rw [sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable a (b n)) (hf.intervalIntegrable (b n) (b (n+1)))]
  change |(∫ t in a..b N, f t) - ∑ i ∈ range N, h * f (c i)| ≤ _
  rw [hsum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range N, |(∫ t in b i..b (i+1), f t) - h * f (c i)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range N, M * h^3 / 4 := by
      apply sum_le_sum
      intro i hi
      have hleft : b i = c i - h / 2 := by dsimp [b, c]; ring
      have hright : b (i + 1) = c i + h / 2 := by simp only [b, c, Nat.cast_add, Nat.cast_one]; ring
      rw [hleft, hright]
      exact benchmark_midpoint_cell f hf (c i) h M (u i) hh hM (hrem i (mem_range.mp hi))
    _ = _ := by simp

/-- A bound on the second derivative gives the pointwise Taylor hypothesis
used in the midpoint rule. Both left and right halves of a cell are covered. -/
theorem benchmark_midpoint_taylor_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (c t M : ℝ) (hderiv : ∀ a ∈ uIoo c t, |iteratedDeriv 2 f a| ≤ M) :
    |f t - (f c + deriv f c * (t - c))| ≤ (M / 2) * (t - c)^2 := by
  by_cases hct : c = t
  · subst t
    simp
  obtain ⟨a, ha, hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hct
    (by
      change ContDiffOn ℝ 2 f (uIcc c t)
      exact hf.contDiffOn)
  have huniq := uniqueDiffOn_uIcc hct c left_mem_uIcc
  have hdiff : DifferentiableAt ℝ f c := (hf.differentiable (by norm_num)) c
  have hder : derivWithin f (uIcc c t) c = deriv f c := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  have htaylor : taylorWithinEval f 1 (uIcc c t) c t = f c + deriv f c * (t - c) := by
    simp [hder, mul_comm]
  rw [← htaylor, hr]
  norm_num [abs_div, abs_mul, abs_pow, sq_abs]
  calc
    _ ≤ M * (t - c)^2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hderiv a ha) (sq_nonneg _))
        (by norm_num)
    _ = _ := by ring


/-- The composite midpoint bound from a second-derivative estimate on the
whole band. No bound at infinity is required. -/
theorem benchmark_midpoint_band_of_second_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (a h M : ℝ) (N : ℕ) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Icc a (a + (N : ℝ) * h), |iteratedDeriv 2 f t| ≤ M) :
    |(∫ t in a..(a + (N : ℝ) * h), f t) -
      ∑ i ∈ range N, h * f (a + ((i : ℝ) + 1/2) * h)| ≤ N * (M * h^3 / 8) := by
  let u (i : ℕ) := deriv f (a + ((i : ℝ) + 1/2) * h)
  have hTaylor (i : ℕ) (hi : i < N) :
      let c := a + ((i : ℝ) + 1/2) * h
      ∀ t ∈ Icc (c - h/2) (c + h/2), |f t - (f c + u i * (t - c))| ≤ (M / 2) * (t - c)^2 := by
    intro c t ht
    apply benchmark_midpoint_taylor_bound f hf c t M
    intro x hx
    have hleft : a ≤ c - h / 2 := by
      dsimp [c]
      nlinarith only [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hh]
    have hright : c + h / 2 ≤ a + (N : ℝ) * h := by
      dsimp [c]
      have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hi)
      nlinarith only [mul_le_mul_of_nonneg_right hi' hh]
    have hc : c ∈ Icc a (a + (N : ℝ) * h) := ⟨by linarith, by linarith⟩
    have ht' : t ∈ Icc a (a + (N : ℝ) * h) := ⟨hleft.trans ht.1, ht.2.trans hright⟩
    exact hderiv x ((uIcc_subset_Icc hc ht') (uIoo_subset_uIcc_self hx))
  have h := benchmark_midpoint_band f hf.continuous a h (M / 2) N hh (by positivity) u hTaylor
  convert h using 1
  ring


end Location
