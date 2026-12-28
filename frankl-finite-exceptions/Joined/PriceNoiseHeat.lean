module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Joined.PriceNoiseDensity

@[expose] public section

/-! Gaussian averages `heat f s x = E f(x + √s G)`: derivatives in `x` along a line,
the derivative in `s`, and the heat equation. All derivatives come from the
derivative of a moment generating function, so no separate domination is needed. -/

open MeasureTheory ProbabilityTheory Real Module Set Filter
open scoped RealInnerProductSpace ENNReal

namespace Diffuse.PriceNoise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section general
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Derivatives of `∫ X^n e^{tX} g` for a weight `g ≥ 0`. -/
lemma hasDerivAt_weighted {g X : Ω → ℝ} (hg : Measurable g) (h0 : ∀ y, 0 ≤ g y)
    {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hi : ∀ u ∈ Ioo a b, Integrable (fun y ↦ rexp (u * X y) * g y) μ) (n : ℕ) :
    HasDerivAt (fun t ↦ ∫ y, X y ^ n * rexp (t * X y) * g y ∂μ)
      (∫ y, X y ^ (n + 1) * rexp (t * X y) * g y ∂μ) t ∧
    Integrable (fun y ↦ X y ^ n * rexp (t * X y) * g y) μ := by
  set ν := μ.withDensity (fun y ↦ ENNReal.ofReal (g y)) with hν
  have hm : Measurable (fun y ↦ ENNReal.ofReal (g y)) := by fun_prop
  have hlt : ∀ᵐ y ∂μ, ENNReal.ofReal (g y) < ∞ := Eventually.of_forall fun y ↦ ENNReal.ofReal_lt_top
  have e : ∀ h : Ω → ℝ, ∫ y, h y ∂ν = ∫ y, h y * g y ∂μ := by
    intro h
    rw [hν, integral_withDensity_eq_integral_toReal_smul hm hlt]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [ENNReal.toReal_ofReal (h0 y), mul_comm]
  have i : ∀ h : Ω → ℝ, Integrable h ν ↔ Integrable (fun y ↦ h y * g y) μ := by
    intro h
    rw [hν, integrable_withDensity_iff hm hlt]
    refine integrable_congr (Eventually.of_forall fun y ↦ ?_)
    simp [ENNReal.toReal_ofReal (h0 y)]
  have hin : t ∈ interior (integrableExpSet X ν) := by
    refine mem_interior.2 ⟨Ioo a b, fun u hu ↦ ?_, isOpen_Ioo, ht⟩
    exact (i _).2 (hi u hu)
  constructor
  · have := hasDerivAt_integral_pow_mul_exp_real hin n
    simpa only [e] using this
  · exact (i _).1 (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hin n)

end general

/-- `E f(x + √s G)`. -/
noncomputable def heat (f : E → ℝ) (s : ℝ) (x : E) : ℝ :=
  ∫ z, f (x + √s • z) ∂(stdGaussian E)

/-- `f` times the heat kernel. -/
noncomputable def ker (f : E → ℝ) (s : ℝ) (x y : E) : ℝ :=
  (2 * π * s) ^ (-(finrank ℝ E : ℝ) / 2) * (f y * rexp (-(1 / (2 * s)) * ‖y - x‖ ^ 2))

/-- First derivative of `heat f s` at `x` in direction `v`. -/
noncomputable def D1 (f : E → ℝ) (s : ℝ) (x v : E) : ℝ :=
  ∫ y, (⟪v, y - x⟫ / s) * ker f s x y

/-- Second derivative of `heat f s` at `x` in direction `v`. -/
noncomputable def D2 (f : E → ℝ) (s : ℝ) (x v : E) : ℝ :=
  (∫ y, (⟪v, y - x⟫ / s) ^ 2 * ker f s x y) - ‖v‖ ^ 2 / s * heat f s x

lemma heat_eq (f : E → ℝ) (x : E) {s : ℝ} (hs : 0 < s) :
    heat f s x = ∫ y, ker f s x y := by
  unfold heat ker
  rw [integral_shift_scale f x hs, integral_const_mul]

variable {f : E → ℝ} {M : ℝ}

lemma integrable_exp_shift {b : ℝ} (hb : 0 < b) (x w : E) :
    Integrable (fun y : E ↦ rexp (-b * ‖y - x‖ ^ 2 + ⟪w, y - x⟫)) :=
  (integrable_exp_quad hb w).comp_sub_right x

lemma integrable_f_exp (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {b : ℝ} (hb : 0 < b) (x w : E) :
    Integrable (fun y : E ↦ f y * rexp (-b * ‖y - x‖ ^ 2 + ⟪w, y - x⟫)) := by
  refine (integrable_exp_shift hb x w).bdd_mul (c := M) hf.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_eq_abs, abs_of_nonneg (h0 y)]; exact hM y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma ker_nonneg (h0 : ∀ y, 0 ≤ f y) {s : ℝ} (hs : 0 < s) (x y : E) : 0 ≤ ker f s x y := by
  have := h0 y
  unfold ker; positivity

omit [FiniteDimensional ℝ E] in
lemma measurable_ker (hf : Measurable f) (s : ℝ) (x : E) : Measurable (ker f s x) := by
  unfold ker
  have : Measurable fun y : E ↦ rexp (-(1 / (2 * s)) * ‖y - x‖ ^ 2) :=
    Continuous.measurable (by fun_prop)
  fun_prop

/-- The basic weighted derivative on a line. -/
lemma line_aux (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {s : ℝ} (hs : 0 < s) (x v : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ y, (⟪v, y - x⟫ / s) ^ n * rexp (t * (⟪v, y - x⟫ / s)) * ker f s x y)
      (∫ y, (⟪v, y - x⟫ / s) ^ (n + 1) * rexp (t * (⟪v, y - x⟫ / s)) * ker f s x y) t ∧
    Integrable (fun y ↦ (⟪v, y - x⟫ / s) ^ n * rexp (t * (⟪v, y - x⟫ / s)) * ker f s x y) := by
  refine hasDerivAt_weighted (X := fun y ↦ ⟪v, y - x⟫ / s) (a := t - 1) (b := t + 1)
    (measurable_ker hf s x) (ker_nonneg h0 hs x) (by simp) (fun u _ ↦ ?_) n
  have h := (integrable_f_exp hf h0 hM (b := 1 / (2 * s)) (by positivity) x ((u / s) • v)).const_mul
    ((2 * π * s) ^ (-(finrank ℝ E : ℝ) / 2))
  refine h.congr (Eventually.of_forall fun y ↦ ?_)
  simp only [ker, exp_add, real_inner_smul_left]
  rw [show u / s * ⟪v, y - x⟫ = u * (⟪v, y - x⟫ / s) by ring]
  ring

/-- `heat` on a line as a moment generating function. -/
lemma heat_line {s : ℝ} (hs : 0 < s) (x v : E) (t : ℝ) :
    heat f s (x + t • v) =
      (∫ y, (⟪v, y - x⟫ / s) ^ 0 * rexp (t * (⟪v, y - x⟫ / s)) * ker f s x y) *
        rexp (-(‖v‖ ^ 2 / (2 * s)) * t ^ 2) := by
  rw [heat_eq f _ hs, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have e : -(1 / (2 * s)) * ‖y - (x + t • v)‖ ^ 2 =
      t * (⟪v, y - x⟫ / s) + -(1 / (2 * s)) * ‖y - x‖ ^ 2 + -(‖v‖ ^ 2 / (2 * s)) * t ^ 2 := by
    rw [show y - (x + t • v) = (y - x) - t • v by abel, norm_sub_sq_real, norm_smul,
      real_inner_smul_right, real_inner_comm, mul_pow, norm_eq_abs, sq_abs]
    field_simp
    ring
  simp only [ker]
  rw [e, exp_add, exp_add]
  ring

lemma integrable_ker_pow (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {s : ℝ} (hs : 0 < s) (x v : E) (n : ℕ) :
    Integrable (fun y ↦ (⟪v, y - x⟫ / s) ^ n * ker f s x y) := by
  simpa using (line_aux hf h0 hM hs x v n 0).2

/-- Both derivatives of the closed form. -/
lemma heat_line_deriv (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {s : ℝ} (hs : 0 < s) (x v : E) (t : ℝ) :
    HasDerivAt (fun t ↦ heat f s (x + t • v))
      (((∫ y, (⟪v, y - x⟫ / s) ^ 1 * rexp (t * (⟪v, y - x⟫ / s)) * ker f s x y) -
        ‖v‖ ^ 2 / s * t * ∫ y, (⟪v, y - x⟫ / s) ^ 0 * rexp (t * (⟪v, y - x⟫ / s)) * ker f s x y) *
        rexp (-(‖v‖ ^ 2 / (2 * s)) * t ^ 2)) t := by
  have h1 := (line_aux hf h0 hM hs x v 0 t).1
  have h2 : HasDerivAt (fun t : ℝ ↦ rexp (-(‖v‖ ^ 2 / (2 * s)) * t ^ 2))
      (rexp (-(‖v‖ ^ 2 / (2 * s)) * t ^ 2) * (-(‖v‖ ^ 2 / (2 * s)) * (2 * t))) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (-(‖v‖ ^ 2 / (2 * s)))).exp
  have h := h1.mul h2
  simp_rw [heat_line hs x v]
  refine h.congr_deriv ?_
  rw [zero_add]
  generalize (∫ y, (⟪v, y - x⟫ / s) ^ 1 * rexp (t * (⟪v, y - x⟫ / s)) * ker f s x y) = A
  generalize (∫ y, (⟪v, y - x⟫ / s) ^ 0 * rexp (t * (⟪v, y - x⟫ / s)) * ker f s x y) = B
  field_simp
  ring

lemma hasDerivAt_heat_zero (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {s : ℝ} (hs : 0 < s) (x v : E) :
    HasDerivAt (fun t : ℝ ↦ heat f s (x + t • v)) (D1 f s x v) 0 := by
  refine (heat_line_deriv hf h0 hM hs x v 0).congr_deriv ?_
  simp [D1]

/-- First derivative along a line, at every time. -/
lemma hasDerivAt_heat (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {s : ℝ} (hs : 0 < s) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ heat f s (x + t • v)) (D1 f s (x + t • v) v) t := by
  have h := hasDerivAt_heat_zero hf h0 hM hs (x + t • v) v
  have h' := HasDerivAt.comp_sub_const (f := fun u : ℝ ↦ heat f s (x + t • v + u • v))
    (f' := D1 f s (x + t • v) v) t t (by simpa using h)
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  simp only
  congr 1
  rw [sub_smul]; abel

/-- Second derivative along a line. -/
lemma hasDerivAt_D1 (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {s : ℝ} (hs : 0 < s) (x v : E) :
    HasDerivAt (fun t : ℝ ↦ D1 f s (x + t • v) v) (D2 f s x v) 0 := by
  have e : ∀ t : ℝ, D1 f s (x + t • v) v = _ := fun t ↦
    (hasDerivAt_heat hf h0 hM hs x v t).unique (heat_line_deriv hf h0 hM hs x v t)
  simp_rw [e]
  have h1 := (line_aux hf h0 hM hs x v 0 0).1
  have h1' := (line_aux hf h0 hM hs x v 1 0).1
  have h2 : HasDerivAt (fun t : ℝ ↦ rexp (-(‖v‖ ^ 2 / (2 * s)) * t ^ 2)) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-(‖v‖ ^ 2 / (2 * s)))).exp
  have h3 := ((hasDerivAt_id (0 : ℝ)).const_mul (‖v‖ ^ 2 / s)).mul h1
  refine ((h1'.sub h3).mul h2).congr_deriv ?_
  simp [D2, heat_eq f x hs]

lemma D1_add (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {s : ℝ} (hs : 0 < s) (x v w : E) : D1 f s x (v + w) = D1 f s x v + D1 f s x w := by
  have hv := integrable_ker_pow hf h0 hM hs x v 1
  have hw := integrable_ker_pow hf h0 hM hs x w 1
  simp only [pow_one] at hv hw
  unfold D1
  rw [← integral_add hv hw]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [inner_add_left]; ring

lemma D1_smul (s : ℝ) (x v : E) (c : ℝ) : D1 f s x (c • v) = c * D1 f s x v := by
  unfold D1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [real_inner_smul_left]; ring

lemma D2_smul (s : ℝ) (x v : E) (c : ℝ) : D2 f s x (c • v) = c ^ 2 * D2 f s x v := by
  unfold D2
  rw [mul_sub, ← integral_const_mul, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [real_inner_smul_left]; ring
  · ring

/-- The heat equation. -/
lemma hasDerivAt_heat_time (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y) (hM : ∀ y, f y ≤ M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {s : ℝ} (hs : 0 < s) (x : E) :
    HasDerivAt (fun s ↦ heat f s x) ((∑ j, D2 f s x (b j)) / 2) s := by
  set d : ℝ := (finrank ℝ E : ℝ) with hd
  have hcard : (Fintype.card ι : ℝ) = d := by
    rw [hd, finrank_eq_card_basis b.toBasis]
  have hβ : (0 : ℝ) < 1 / (2 * s) := by positivity
  have hi : ∀ u ∈ Ioo (0 : ℝ) (1 / (2 * s) + 1),
      Integrable (fun y : E ↦ rexp (u * (-‖y - x‖ ^ 2)) * f y) := by
    intro u hu
    refine (integrable_f_exp hf h0 hM hu.1 x 0).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [inner_zero_left, add_zero]
    rw [mul_comm]; congr 2; ring
  have hG := (hasDerivAt_weighted (X := fun y : E ↦ -‖y - x‖ ^ 2) hf h0
    (t := 1 / (2 * s)) ⟨hβ, by linarith⟩ hi 0).1
  have hin : HasDerivAt (fun s : ℝ ↦ 1 / (2 * s)) (-(1 / (2 * s ^ 2))) s := by
    have := ((hasDerivAt_id s).const_mul 2).inv (by simpa using hs.ne')
    simp only [id, one_div] at this ⊢
    refine this.congr_deriv ?_
    field_simp
  have hp : HasDerivAt (fun s : ℝ ↦ (2 * π * s) ^ (-d / 2))
      ((2 * π) * (-d / 2) * (2 * π * s) ^ (-d / 2 - 1)) s := by
    have := ((hasDerivAt_id s).const_mul (2 * π)).rpow_const (p := -d / 2)
      (Or.inl (by simp only [id]; positivity))
    simpa using this
  have hmain := hp.mul (hG.comp s hin)
  have ev : (fun s ↦ heat f s x) =ᶠ[nhds s] fun s ↦ (2 * π * s) ^ (-d / 2) *
      ((fun t ↦ ∫ y : E, (-‖y - x‖ ^ 2) ^ 0 * rexp (t * (-‖y - x‖ ^ 2)) * f y) ∘
        fun s : ℝ ↦ 1 / (2 * s)) s := by
    filter_upwards [lt_mem_nhds hs] with u hu
    rw [heat, integral_shift_scale f x hu]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [pow_zero, one_mul]
    rw [mul_comm]; congr 2; ring
  refine (hmain.congr_of_eventuallyEq ev).congr_deriv ?_
  have hsum : ∑ j, D2 f s x (b j) =
      (∫ y, ‖y - x‖ ^ 2 * ker f s x y) / s ^ 2 - d / s * heat f s x := by
    unfold D2
    rw [Finset.sum_sub_distrib, ← integral_finsetSum _
      (fun j _ ↦ integrable_ker_pow hf h0 hM hs x (b j) 2), ← integral_div]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [div_pow]
      rw [← Finset.sum_mul, ← Finset.sum_div, b.sum_sq_inner_right]
      ring
    · simp [hcard]; ring
  have hk : ∫ y, ‖y - x‖ ^ 2 * ker f s x y = -((2 * π * s) ^ (-d / 2) *
      ∫ y : E, (-‖y - x‖ ^ 2) ^ (0 + 1) * rexp (1 / (2 * s) * (-‖y - x‖ ^ 2)) * f y) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [ker, zero_add, pow_one, ← hd]
    rw [show 1 / (2 * s) * (-‖y - x‖ ^ 2) = -(1 / (2 * s)) * ‖y - x‖ ^ 2 by ring]
    ring
  have hh : heat f s x = (2 * π * s) ^ (-d / 2) *
      ∫ y : E, (-‖y - x‖ ^ 2) ^ 0 * rexp (1 / (2 * s) * (-‖y - x‖ ^ 2)) * f y := ev.self_of_nhds
  rw [hsum, hk, hh]
  have hr : (2 * π * s) ^ (-d / 2 - 1) = (2 * π * s) ^ (-d / 2) / (2 * π * s) := by
    rw [rpow_sub_one (by positivity)]
  rw [hr]
  simp only [Function.comp]
  field_simp
  ring

end Diffuse.PriceNoise
