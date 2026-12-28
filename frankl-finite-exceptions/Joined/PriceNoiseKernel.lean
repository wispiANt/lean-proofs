module

public import Joined.PriceNoiseHeat
public import Joined.PriceNoisePair

@[expose] public section

/-! Decay of `T_c φ` as `c → 0` for `φ` orthogonal to polynomials of degree `< k`, `k = 1, 2`,
and the contraction `‖T_c φ‖ ≤ c^k ‖φ‖`. No completeness of Hermite polynomials is used:
the decay for small `c` is an explicit Gaussian integral, and repeated squaring
`‖T_c φ‖⁴ ≤ ‖φ‖² ‖T_{c²} φ‖²` removes the constant. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Diffuse.PriceNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma integral_exp_quad {b : ℝ} (hb : 0 < b) (w : E) :
    ∫ v : E, rexp (-b * ‖v‖ ^ 2 + ⟪w, v⟫) =
      (π / b) ^ ((finrank ℝ E : ℝ) / 2) * rexp (‖w‖ ^ 2 / (4 * b)) := by
  have e : ∀ v : E, rexp (-b * ‖v‖ ^ 2 + ⟪w, v⟫) =
      rexp (-b * ‖v - (1 / (2 * b)) • w‖ ^ 2) * rexp (‖w‖ ^ 2 / (4 * b)) := by
    intro v
    rw [← exp_add]; congr 1
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs,
      real_inner_comm]
    field_simp; ring
  simp_rw [e]
  rw [integral_mul_const, integral_sub_right_eq_self (fun v : E ↦ rexp (-b * ‖v‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb]

/-- Integrability of `exp(a|x|²)` for `a < 1/2`. -/
lemma integrable_exp_sq {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : E ↦ rexp (a * ‖x‖ ^ 2)) (stdGaussian E) := by
  rw [stdGaussian_eq_withDensity, integrable_withDensity_iff
    (by have := (continuous_dens (E := E)).measurable; fun_prop)
    (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  have h := (integrable_exp_quad (E := E) (b := 1 / 2 - a) (by linarith) 0).const_mul
    ((2 * π) ^ (-(finrank ℝ E : ℝ) / 2))
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [inner_zero_left, add_zero, ENNReal.toReal_ofReal (dens_pos x).le]
  rw [dens, mul_left_comm, ← exp_add]; congr 2; ring

/-- The kernel of `T c` relative to the Gaussian measure. -/
noncomputable def mker (c : ℝ) (x y : E) : ℝ :=
  (1 - c ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) *
    rexp (-(1 / (2 * (1 - c ^ 2))) * ‖y - c • x‖ ^ 2 + ‖y‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_mker (c : ℝ) (x : E) : Continuous (mker c x) := by unfold mker; fun_prop

variable {c : ℝ}

lemma T_eq_mker (hc : c ^ 2 < 1) (φ : E → ℝ) (x : E) :
    T c φ x = ∫ y, φ y * mker c x y ∂(stdGaussian E) := by
  have h : 0 < 1 - c ^ 2 := by linarith
  rw [T, integral_shift_scale φ (c • x) h, integral_stdGaussian, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [mker, dens]
  rw [mul_rpow (by positivity) h.le, exp_add,
    show -(1 / 2) * ‖y‖ ^ 2 = -(‖y‖ ^ 2 / 2) by ring, exp_neg (‖y‖ ^ 2 / 2)]
  field_simp

/-- The second moment of the kernel. -/
lemma mker_sq (hc : c ^ 2 < 1) (x : E) :
    Integrable (fun y ↦ mker c x y ^ 2) (stdGaussian E) ∧
    ∫ y, mker c x y ^ 2 ∂(stdGaussian E) =
      (1 - c ^ 4) ^ (-(finrank ℝ E : ℝ) / 2) * rexp (c ^ 2 / (1 + c ^ 2) * ‖x‖ ^ 2) := by
  have h : 0 < 1 - c ^ 2 := by linarith
  have h' : 0 < 1 + c ^ 2 := by positivity
  set d : ℝ := (finrank ℝ E : ℝ)
  set b : ℝ := (1 + c ^ 2) / (2 * (1 - c ^ 2)) with hb
  have hb0 : 0 < b := by positivity
  set w : E := (2 * c / (1 - c ^ 2)) • x with hw
  set K : ℝ := ((1 - c ^ 2) ^ (-d / 2)) ^ 2 * (2 * π) ^ (-d / 2) *
    rexp (-(c ^ 2 / (1 - c ^ 2) * ‖x‖ ^ 2)) with hK
  have e : ∀ y : E, mker c x y ^ 2 * dens y = K * rexp (-b * ‖y‖ ^ 2 + ⟪w, y⟫) := by
    intro y
    have e1 : rexp (-(1 / (2 * (1 - c ^ 2))) * ‖y - c • x‖ ^ 2 + ‖y‖ ^ 2 / 2) ^ 2 *
        rexp (-(1 / 2) * ‖y‖ ^ 2) = rexp (-(c ^ 2 / (1 - c ^ 2) * ‖x‖ ^ 2)) *
          rexp (-b * ‖y‖ ^ 2 + ⟪w, y⟫) := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add]; congr 1
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs, hw,
        real_inner_smul_left, real_inner_comm, hb]
      field_simp; ring
    simp only [mker, dens, hK]
    calc _ = ((1 - c ^ 2) ^ (-d / 2)) ^ 2 * (2 * π) ^ (-d / 2) *
          (rexp (-(1 / (2 * (1 - c ^ 2))) * ‖y - c • x‖ ^ 2 + ‖y‖ ^ 2 / 2) ^ 2 *
            rexp (-(1 / 2) * ‖y‖ ^ 2)) := by ring
      _ = _ := by rw [e1]; ring
  constructor
  · rw [stdGaussian_eq_withDensity, integrable_withDensity_iff
      (by have := (continuous_dens (E := E)).measurable; fun_prop)
      (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
    refine ((integrable_exp_quad hb0 w).const_mul K).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [ENNReal.toReal_ofReal (dens_pos y).le, e]
  · rw [integral_stdGaussian]
    simp only [e]
    rw [integral_const_mul, integral_exp_quad hb0, hK]
    have e2 : rexp (-(c ^ 2 / (1 - c ^ 2) * ‖x‖ ^ 2)) * rexp (‖w‖ ^ 2 / (4 * b)) =
        rexp (c ^ 2 / (1 + c ^ 2) * ‖x‖ ^ 2) := by
      rw [← exp_add]; congr 1
      rw [hw, norm_smul, mul_pow, norm_eq_abs, sq_abs, hb]
      field_simp; ring
    have e3 : ((1 - c ^ 2) ^ (-d / 2)) ^ 2 * (2 * π) ^ (-d / 2) * (π / b) ^ (d / 2) =
        (1 - c ^ 4) ^ (-d / 2) := by
      have e4 : π / b = (2 * π) * ((1 - c ^ 2) / (1 + c ^ 2)) := by rw [hb]; field_simp
      have h2π : (0 : ℝ) ≤ 2 * π := by positivity
      have hq : 0 ≤ (1 - c ^ 2) / (1 + c ^ 2) := by positivity
      rw [e4, mul_rpow h2π hq, div_rpow h.le h'.le,
        show 1 - c ^ 4 = (1 - c ^ 2) * (1 + c ^ 2) by ring, mul_rpow h.le h'.le, neg_div,
        rpow_neg h.le, rpow_neg h'.le, rpow_neg h2π]
      have p1 : 0 < (1 - c ^ 2) ^ (d / 2) := by positivity
      have p2 : 0 < (1 + c ^ 2) ^ (d / 2) := by positivity
      have p3 : 0 < (2 * π) ^ (d / 2) := by positivity
      field_simp
    calc _ = (((1 - c ^ 2) ^ (-d / 2)) ^ 2 * (2 * π) ^ (-d / 2) * (π / b) ^ (d / 2)) *
          (rexp (-(c ^ 2 / (1 - c ^ 2) * ‖x‖ ^ 2)) * rexp (‖w‖ ^ 2 / (4 * b))) := by ring
      _ = _ := by rw [e2, e3]

lemma mker_memLp (hc : c ^ 2 < 1) (x : E) : MemLp (mker c x) 2 (stdGaussian E) :=
  (memLp_two_iff_integrable_sq (continuous_mker c x).aestronglyMeasurable).2 (mker_sq hc x).1

/-! ### Linear functions -/

lemma integrable_exp_mul_norm (a : ℝ) :
    Integrable (fun x : E ↦ rexp (a * ‖x‖)) (stdGaussian E) := by
  refine ((integrable_exp_sq (E := E) (a := 1 / 4) (by norm_num)).const_mul (rexp (a ^ 2))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
  nlinarith [sq_nonneg (‖x‖ / 2 - a)]

lemma memLp_inner (v : E) : MemLp (fun x : E ↦ ⟪v, x⟫) 2 (stdGaussian E) := by
  refine (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2 ?_
  refine ((integrable_exp_sq (E := E) (a := 1 / 4) (by norm_num)).const_mul (4 * ‖v‖ ^ 2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ⟪v, x⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq.2 (by
      rw [abs_mul, abs_norm, abs_norm]; exact abs_real_inner_le_norm v x)
  have h2 := add_one_le_exp (1 / 4 * ‖x‖ ^ 2)
  calc ⟪v, x⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 := h1
    _ ≤ ‖v‖ ^ 2 * (4 * rexp (1 / 4 * ‖x‖ ^ 2)) := by gcongr; linarith
    _ = _ := by ring

lemma integral_inner (v : E) : ∫ x, ⟪v, x⟫ ∂(stdGaussian E) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ v)

lemma integral_inner_sq (v : E) : ∫ x, ⟪v, x⟫ ^ 2 ∂(stdGaussian E) = ‖v‖ ^ 2 := by
  have h := variance_dual_stdGaussian (E := E) (innerSL ℝ v)
  rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at h
  simpa using h

lemma T_one (c : ℝ) (x : E) : T c (fun _ ↦ 1) x = 1 := by simp [T]

lemma T_inner (c : ℝ) (v x : E) : T c (fun y ↦ ⟪v, y⟫) x = c * ⟪v, x⟫ := by
  have hi : Integrable (fun y : E ↦ ⟪v, y⟫) (stdGaussian E) :=
    (memLp_inner v).integrable (by norm_num)
  simp only [T, inner_add_right, real_inner_smul_right]
  rw [integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul (√(1 - c ^ 2)) (fun y : E ↦ ⟪v, y⟫), integral_inner]
  simp

/-! ### Pointwise decay -/

variable {φ : E → ℝ}

/-- A common integrable majorant. -/
noncomputable def maj (x : E) : ℝ :=
  ((finrank ℝ E : ℝ) + 128) * rexp (3 / 8 * ((finrank ℝ E : ℝ) + ‖x‖ ^ 2))

lemma integrable_maj : Integrable (maj : E → ℝ) (stdGaussian E) := by
  have h := (integrable_exp_sq (E := E) (a := 3 / 8) (by norm_num)).const_mul
    (((finrank ℝ E : ℝ) + 128) * rexp (3 / 8 * (finrank ℝ E : ℝ)))
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [maj]
  rw [mul_add (3 / 8 : ℝ), exp_add]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma maj_nonneg (x : E) : 0 ≤ maj x := by unfold maj; positivity

lemma mker_sq_le (h0 : 0 ≤ c) (hc : c ≤ 1 / 2) (x : E) :
    ∫ y, mker c x y ^ 2 ∂(stdGaussian E) ≤
      rexp (c ^ 4 * (finrank ℝ E : ℝ) + c ^ 2 * ‖x‖ ^ 2) := by
  have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
  have hc4 : c ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg c]
  rw [(mker_sq (by linarith) x).2, exp_add]
  set d : ℝ := (finrank ℝ E : ℝ)
  have hd : 0 ≤ d := by positivity
  have h1 : 0 < 1 - c ^ 4 := by linarith
  refine mul_le_mul ?_ (exp_le_exp.2 ?_) (exp_pos _).le (exp_pos _).le
  · have h2 : (1 - c ^ 4)⁻¹ ≤ rexp (2 * c ^ 4) := by
      have h3 : (1 - c ^ 4)⁻¹ ≤ 2 * c ^ 4 + 1 := by
        rw [inv_le_iff_one_le_mul₀ h1]
        have : 0 ≤ c ^ 4 := by positivity
        nlinarith
      exact h3.trans (add_one_le_exp _)
    calc (1 - c ^ 4) ^ (-d / 2) = ((1 - c ^ 4)⁻¹) ^ (d / 2) := by
          rw [neg_div, rpow_neg h1.le, inv_rpow h1.le]
      _ ≤ (rexp (2 * c ^ 4)) ^ (d / 2) := by gcongr
      _ = rexp (c ^ 4 * d) := by rw [← exp_mul]; congr 1; ring
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg c])

lemma exp_quad_bound {q : ℝ} (hq : 0 ≤ q) : rexp q ≤ 1 + q + q ^ 2 * rexp q := by
  have h := exp_pos q
  have h1 := add_one_le_exp (-q)
  have h2 : rexp q * rexp (-q) = 1 := by rw [← exp_add]; simp
  have h3 : rexp q * (1 - q) ≤ 1 := by nlinarith
  rcases le_total q 1 with h4 | h4
  · nlinarith [mul_nonneg hq (sub_nonneg.2 h3)]
  · have : rexp q ≤ q ^ 2 * rexp q := le_mul_of_one_le_left h.le (by nlinarith)
    linarith

/-- Elementary bounds of the exponent. -/
lemma exp_bounds {c d y : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hd : 0 ≤ d) (hy : 0 ≤ y) :
    rexp (c ^ 4 * d + c ^ 2 * y) - 1 ≤ c ^ 2 * ((d + 128) * rexp (3 / 8 * (d + y))) ∧
    rexp (c ^ 4 * d + c ^ 2 * y) - 1 - c ^ 2 * y ≤
      c ^ 4 * ((d + 128) * rexp (3 / 8 * (d + y))) := by
  have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hc4 : c ^ 4 = c ^ 2 * c ^ 2 := by ring
  set q := c ^ 4 * d + c ^ 2 * y with hq
  set z := d + y with hz
  have hz0 : 0 ≤ z := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hqz : q ≤ c ^ 2 * z := by rw [hq, hz, hc4]; nlinarith [mul_nonneg hc0 hd]
  have hqz' : q ≤ z / 4 := by nlinarith
  have e1 : rexp q ≤ rexp (z / 4) := exp_le_exp.2 hqz'
  have e2 : rexp (z / 4) * rexp (z / 8) = rexp (3 / 8 * z) := by rw [← exp_add]; congr 1; ring
  have e3 := exp_pos (z / 4)
  have b1 : z ≤ 8 * rexp (z / 8) := by linarith [add_one_le_exp (z / 8)]
  have b2 : z ^ 2 ≤ 128 * rexp (z / 8) := by
    have := quadratic_le_exp_of_nonneg (show 0 ≤ z / 8 by positivity)
    nlinarith
  have b3 : 1 ≤ rexp (3 / 8 * z) := one_le_exp (by positivity)
  constructor
  · have h1 : rexp q - 1 ≤ q * rexp q := by
      have h1 := add_one_le_exp (-q)
      have h2 : rexp q * rexp (-q) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos q]
    have h2 : q * rexp q ≤ c ^ 2 * z * rexp (z / 4) := by gcongr
    have h3 : z * rexp (z / 4) ≤ 8 * rexp (3 / 8 * z) := by rw [← e2]; nlinarith
    have h4 : c ^ 2 * (z * rexp (z / 4)) ≤ c ^ 2 * ((d + 128) * rexp (3 / 8 * z)) := by
      refine mul_le_mul_of_nonneg_left (h3.trans ?_) hc0
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    linarith
  · have h1 := exp_quad_bound hq0
    have h2 : q ^ 2 * rexp q ≤ (c ^ 2 * z) ^ 2 * rexp (z / 4) := by gcongr
    have h3 : z ^ 2 * rexp (z / 4) ≤ 128 * rexp (3 / 8 * z) := by rw [← e2]; nlinarith
    have h4 : c ^ 4 * (z ^ 2 * rexp (z / 4)) ≤ c ^ 4 * (128 * rexp (3 / 8 * z)) := by gcongr
    have h5 : c ^ 4 * d ≤ c ^ 4 * (d * rexp (3 / 8 * z)) := by
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hd b3) (by positivity)
    have e4 : (c ^ 2 * z) ^ 2 * rexp (z / 4) = c ^ 4 * (z ^ 2 * rexp (z / 4)) := by ring
    have e5 : c ^ 4 * ((d + 128) * rexp (3 / 8 * z)) =
        c ^ 4 * (d * rexp (3 / 8 * z)) + c ^ 4 * (128 * rexp (3 / 8 * z)) := by ring
    rw [e5]; linarith

end Diffuse.PriceNoise
