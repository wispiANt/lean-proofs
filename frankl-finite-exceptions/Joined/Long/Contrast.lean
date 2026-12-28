module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Joined.Long.MeanBound

@[expose] public section

/-! §33.2. The two elementary inequalities (α) and (β) of the contrast correction
and the bound of the nonlinear part near the origin. -/

open MeasureTheory intervalIntegral Set

namespace WindowLong

theorem gauss_continuous (c : ℝ) : Continuous (gauss c) := by unfold gauss; fun_prop

theorem gauss_pos (c x : ℝ) : 0 < gauss c x := Real.exp_pos _

/-- R(x,u) = ψ(x+u) - ψ(x) - u φ(x). -/
noncomputable def taylorRest (c x u : ℝ) : ℝ :=
  gaussPrim c (x + u) - gaussPrim c x - u * gauss c x

/-- χ on [-1,1], where the cutoff profile equals one. -/
noncomputable def expPrim (A u : ℝ) : ℝ := (Real.exp (A * u) - 1) / A - u

theorem taylorRest_eq (c x u : ℝ) :
    taylorRest c x u = ∫ s in (0 : ℝ)..u, (gauss c (x + s) - gauss c x) := by
  have hi (a b : ℝ) : IntervalIntegrable (gauss c) volume a b :=
    (gauss_continuous c).intervalIntegrable a b
  have h1 : Continuous fun s => gauss c (x + s) := (gauss_continuous c).comp (by fun_prop)
  rw [integral_sub (h1.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, integral_comp_add_left (fun s => gauss c s) x]
  unfold taylorRest gaussPrim
  rw [integral_interval_sub_left (hi _ _) (hi _ _)]
  simp

theorem expPrim_eq {A : ℝ} (hA : A ≠ 0) (u : ℝ) :
    expPrim A u = ∫ s in (0 : ℝ)..u, (Real.exp (A * s) - 1) := by
  have h1 : Continuous fun s : ℝ => Real.exp (A * s) := by fun_prop
  rw [integral_sub (h1.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_comp_mul_left (fun s => Real.exp s) hA, integral_exp]
  unfold expPrim
  simp
  ring

/-- Pointwise comparison for a positive increment. -/
theorem gauss_forward {c x A s : ℝ} (hc : 0 ≤ c) (hA : 2 * c * (|x| + 1) ≤ A)
    (hs : 0 ≤ s) :
    gauss c (x + s) - gauss c x ≤
      gauss c x * ((1 - Real.exp (-(A / 2)) / 2) * (Real.exp (A * s) - 1)) := by
  have h1 : gauss c (x + s) ≤ gauss c x * Real.exp (A * s / 2) := by
    unfold gauss
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : -(x * s) ≤ |x| * s := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le x) hs; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc
    have h4 := mul_le_mul_of_nonneg_right hA hs
    have h5 : 0 ≤ c * s := mul_nonneg hc hs
    nlinarith only [h3, h4, h5, mul_nonneg hc (sq_nonneg s)]
  have hy : 1 ≤ Real.exp (A * s / 2) := Real.one_le_exp (by
    have : 0 ≤ A := le_trans (by positivity) hA
    positivity)
  have hsq : Real.exp (A * s) = Real.exp (A * s / 2)^2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hm : Real.exp (-(A / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ A := le_trans (by positivity) hA
    linarith)
  have key : Real.exp (A * s / 2) - 1 ≤
      (1 - Real.exp (-(A / 2)) / 2) * (Real.exp (A * s) - 1) := by
    rw [hsq]
    nlinarith only [hy, mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (one_le_pow₀ hy (n := 2)))]
  have := mul_le_mul_of_nonneg_left key (gauss_pos c x).le
  linarith

/-- Pointwise comparison for a negative increment of size at most one. -/
theorem gauss_backward {c x A z : ℝ} (hc : 0 ≤ c) (hA : 2 * c * (|x| + 1) ≤ A)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    gauss c x - gauss c (x - z) ≤
      gauss c x * ((1 - Real.exp (-(A / 2)) / 2) * (1 - Real.exp (-(A * z)))) := by
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have h1 : gauss c x * Real.exp (-(A * z / 2)) ≤ gauss c (x - z) := by
    unfold gauss
    rw [← Real.exp_add, Real.exp_le_exp]
    have h2 : -(x * z) ≤ |x| * z := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le x) hz; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc
    have h4 := mul_le_mul_of_nonneg_right hA hz
    have h5 : c * z^2 ≤ c * z := mul_le_mul_of_nonneg_left (by nlinarith only [hz, hz']) hc
    nlinarith only [h3, h4, h5, mul_nonneg hc hz]
  set y := Real.exp (-(A * z / 2)) with hy
  set m := Real.exp (-(A / 2)) with hm
  have hm0 : 0 < m := Real.exp_pos _
  have hmy : m ≤ y := Real.exp_le_exp.mpr (by nlinarith only [hA0, hz'])
  have hy1 : y ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg hA0 hz; linarith)
  have hsq : Real.exp (-(A * z)) = y^2 := by
    rw [hy, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have key : 1 - y ≤ (1 - m / 2) * (1 - Real.exp (-(A * z))) := by
    rw [hsq]
    have h2 : 1 ≤ (1 - m / 2) * (1 + y) := by nlinarith only [hm0, hmy, hy1]
    have := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hy1)
    linarith
  have := mul_le_mul_of_nonneg_left key (gauss_pos c x).le
  linarith

/-- (α): for `|u| ≤ 1` the nonlinear part is at most `(1 - m/2) χ(u)`, relative to `φ(x)`. -/
theorem contrast_alpha {c x A u : ℝ} (hc : 0 < c) (hA : 2 * c * (|x| + 1) ≤ A) (hu : |u| ≤ 1) :
    taylorRest c x u ≤ gauss c x * ((1 - Real.exp (-(A / 2)) / 2) * expPrim A u) := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hc1 : Continuous fun s => gauss c (x + s) - gauss c x :=
    ((gauss_continuous c).comp (by fun_prop)).sub continuous_const
  have hc2 : Continuous fun s : ℝ =>
      gauss c x * ((1 - Real.exp (-(A / 2)) / 2) * (Real.exp (A * s) - 1)) := by fun_prop
  have e : gauss c x * ((1 - Real.exp (-(A / 2)) / 2) * expPrim A u) =
      ∫ s in (0 : ℝ)..u,
        gauss c x * ((1 - Real.exp (-(A / 2)) / 2) * (Real.exp (A * s) - 1)) := by
    rw [expPrim_eq hA0.ne', intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [taylorRest_eq, e]
  rcases le_total 0 u with h | h
  · exact integral_mono_on h (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
      fun s hs => gauss_forward hc.le hA hs.1
  · rw [integral_symm u 0, integral_symm u 0, neg_le_neg_iff]
    refine integral_mono_on h (hc2.intervalIntegrable _ _) (hc1.intervalIntegrable _ _)
      fun s hs => ?_
    have := gauss_backward (z := -s) hc.le hA (by linarith [hs.2])
      (by linarith [(abs_le.mp hu).1, hs.1])
    rw [sub_neg_eq_add, mul_neg, neg_neg] at this
    linarith

theorem expPrim_lower {A u : ℝ} (hA : 0 < A) (hu : |u| ≤ 1) :
    A * Real.exp (-A) * u^2 / 2 ≤ expPrim A u := by
  have hi1 : Continuous fun s : ℝ => Real.exp (A * s) - 1 := by fun_prop
  have hi2 : Continuous fun s : ℝ => A * Real.exp (-A) * s := by fun_prop
  have e : A * Real.exp (-A) * u^2 / 2 = ∫ s in (0 : ℝ)..u, A * Real.exp (-A) * s := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hm : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [e, expPrim_eq hA.ne']
  rcases le_total 0 u with h | h
  · refine integral_mono_on h (hi2.intervalIntegrable _ _) (hi1.intervalIntegrable _ _)
      fun s hs => ?_
    have h1 := Real.add_one_le_exp (A * s)
    have h2 := mul_le_mul_of_nonneg_left hm (mul_nonneg hA.le hs.1)
    linarith
  · rw [integral_symm u 0, integral_symm u 0, neg_le_neg_iff]
    refine integral_mono_on h (hi1.intervalIntegrable _ _) (hi2.intervalIntegrable _ _)
      fun s hs => ?_
    -- 1 - exp(-A|s|) ≥ A|s| exp(-A|s|) ≥ A|s| exp(-A)
    have h1 := Real.add_one_le_exp (-(A * s))
    have h2 : Real.exp (-A) ≤ Real.exp (A * s) := Real.exp_le_exp.mpr (by
      have := (abs_le.mp hu).1
      nlinarith only [hs.1, this, hA])
    have h3 : Real.exp (A * s) * Real.exp (-(A * s)) = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (A * s)).le
    have h5 : 0 ≤ -(A * s) := by have := mul_nonneg hA.le (neg_nonneg.mpr hs.2); linarith
    have h6 := mul_le_mul_of_nonneg_right h2 h5
    linarith

/-- (β): a small second increment costs a small fraction of χ and a square. -/
theorem contrast_beta {A u w : ℝ} (hA : 0 < A) (hu : |u| ≤ 1) :
    (1 - Real.exp (-(A / 2)) / 16) * expPrim A u - 8 * A * Real.exp (7 / 2 * A) * w^2 ≤
      expPrim A (u + w) := by
  set m := Real.exp (-(A / 2)) with hm
  have hm0 : 0 < m := Real.exp_pos _
  -- tangent line
  have htan : expPrim A u + (Real.exp (A * u) - 1) * w ≤ expPrim A (u + w) := by
    unfold expPrim
    have h1 := Real.add_one_le_exp (A * w)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (A * u)).le
    rw [← Real.exp_add, ← mul_add] at h2
    have h3 : (Real.exp (A * u) + Real.exp (A * u) * (A * w) - 1) / A ≤
        (Real.exp (A * (u + w)) - 1) / A := div_le_div_of_nonneg_right (by linarith) hA.le
    have h4 : (Real.exp (A * u) + Real.exp (A * u) * (A * w) - 1) / A =
        (Real.exp (A * u) - 1) / A + Real.exp (A * u) * w := by field_simp; ring
    linarith
  have hd : |Real.exp (A * u) - 1| ≤ A * Real.exp A * |u| := by
    rcases le_total 0 u with h | h
    · have h0 : 0 ≤ A * u := mul_nonneg hA.le h
      have h1 := Real.add_one_le_exp (-(A * u))
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (A * u)).le
      have h3 : Real.exp (A * u) * Real.exp (-(A * u)) = 1 := by rw [← Real.exp_add]; simp
      have h4 : Real.exp (A * u) ≤ Real.exp A := Real.exp_le_exp.mpr (by
        have := (abs_le.mp hu).2
        nlinarith only [this, hA])
      have h5 := mul_le_mul_of_nonneg_right h4 h0
      rw [abs_of_nonneg (by linarith [Real.one_le_exp h0]), abs_of_nonneg h]
      linarith
    · have h0 : 0 ≤ -(A * u) := by have := mul_nonneg hA.le (neg_nonneg.mpr h); linarith
      have h1 := Real.add_one_le_exp (A * u)
      have h2 : Real.exp (A * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h3 := mul_le_mul_of_nonneg_right (Real.one_le_exp hA.le) h0
      rw [abs_of_nonpos (by linarith), abs_of_nonpos h]
      linarith
  have hlow := expPrim_lower hA hu
  set E := Real.exp A with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hinv : Real.exp (-A) = E⁻¹ := Real.exp_neg A
  have hprod : 8 * A * Real.exp (7 / 2 * A) = 8 * A * E^3 / m := by
    rw [hm, hE, ← Real.exp_nat_mul, mul_div_assoc, ← Real.exp_sub]; congr 2; push_cast; ring
  rw [hprod]
  have hY : |(Real.exp (A * u) - 1) * w| ≤ m / 16 * (A * E⁻¹ * u^2 / 2) + 8 * A * E^3 / m * w^2 := by
    rw [abs_mul, ← sq_abs u, ← sq_abs w]
    refine (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans ?_
    have key : 0 ≤ A / (32 * m * E) * (m * |u| - 16 * E^2 * |w|)^2 := by positivity
    have e : A / (32 * m * E) * (m * |u| - 16 * E^2 * |w|)^2 =
        m / 16 * (A * E⁻¹ * |u|^2 / 2) + 8 * A * E^3 / m * |w|^2 - A * E * |u| * |w| := by
      field_simp; ring
    linarith
  rw [hinv] at hlow
  have h5 := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ m / 16)
  linarith [(abs_le.mp hY).1]

end WindowLong
