module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Tilted
public import Joined.Components

@[expose] public section

/-! A finite-dimensional Gaussian translation as exponential tilting (§6). -/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace Diffuse

private theorem stdGaussian_integrable_exp {n : ℕ} (v : Vec n) :
    Integrable (fun x => Real.exp (inner ℝ v x)) (stdGaussian (Vec n)) := by
  let γ := stdGaussian (Vec n)
  let L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have hm : Integrable (fun x : ℝ => Real.exp x) (γ.map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    simpa using integrable_exp_mul_gaussianReal (t := 1)
      (μ := γ[L]) (v := (variance L γ).toNNReal)
  exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable
    (fun x : ℝ => Real.exp x) (γ.map L)) L.continuous.measurable.aemeasurable).mp hm

private theorem stdGaussian_integral_exp {n : ℕ} (v : Vec n) :
    (∫ x, Real.exp (inner ℝ v x) ∂stdGaussian (Vec n)) = Real.exp (‖v‖ ^ 2 / 2) := by
  let γ := stdGaussian (Vec n)
  let L : StrongDual ℝ (Vec n) := innerSL ℝ v
  have he := integral_map (μ := γ) (f := fun x : ℝ => Real.exp x)
    L.continuous.measurable.aemeasurable (by fun_prop)
  change (∫ x, Real.exp (L x) ∂γ) = _
  rw [← he, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]
  have hm := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ))
    (v := (‖v‖ ^ 2).toNNReal)) 1
  simpa [mgf, Real.coe_toNNReal _ (sq_nonneg _)] using hm

/-- A Gaussian translated by `h` is the exponential tilt in direction `h`.
The proof tests all one-dimensional projections by their entire
moment-generating functions. -/
theorem stdGaussian_translate_eq_tilt {n : ℕ} (h : Vec n) :
    (stdGaussian (Vec n)).map (fun x => x + h) =
      (stdGaussian (Vec n)).tilted (fun x => inner ℝ h x) := by
  let γ := stdGaussian (Vec n)
  let μ := γ.map (fun x => x + h)
  let ν := γ.tilted (fun x => inner ℝ h x)
  have : IsFiniteMeasure μ := γ.isFiniteMeasure_map _
  have hvI := stdGaussian_integrable_exp h
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hvI
  apply Measure.ext_of_charFunDual
  funext L
  change charFunDual μ L = charFunDual ν L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  let w : Vec n := (InnerProductSpace.toDual ℝ (Vec n)).symm L
  have hw (x : Vec n) : inner ℝ w x = L x :=
    InnerProductSpace.toDual_symm_apply
  have h₁ (t : ℝ) : mgf L μ t = Real.exp (t * inner ℝ w h) * Real.exp (‖t • w‖ ^ 2 / 2) := by
    unfold mgf μ
    rw [integral_map (by fun_prop : AEMeasurable (fun x => x + h) γ) (by fun_prop)]
    have he (x : Vec n) : Real.exp (t * L (x + h)) =
        Real.exp (t * inner ℝ w h) * Real.exp (inner ℝ (t • w) x) := by
      rw [← hw, inner_add_right, real_inner_smul_left, mul_add, Real.exp_add, mul_comm]
    simp_rw [he, integral_const_mul]
    rw [stdGaussian_integral_exp]
  have h₂ (t : ℝ) : mgf L ν t = Real.exp (t * inner ℝ w h) * Real.exp (‖t • w‖ ^ 2 / 2) := by
    unfold mgf ν
    rw [integral_tilted]
    have hmul (x : Vec n) : Real.exp (inner ℝ h x) * Real.exp (t * L x) =
        Real.exp (inner ℝ (h + t • w) x) := by
      rw [← hw, inner_add_left, real_inner_smul_left, Real.exp_add]
    simp only [smul_eq_mul, div_mul_eq_mul_div, hmul, integral_div]
    rw [stdGaussian_integral_exp, stdGaussian_integral_exp]
    rw [← Real.exp_sub, ← Real.exp_add]
    congr 1
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w h]
    ring
  have hmgf : mgf L μ = mgf L ν := funext fun t => (h₁ t).trans (h₂ t).symm
  have hdomain : integrableExpSet L μ = univ := by
    ext t
    apply iff_true_intro
    apply mgf_pos_iff.mp
    rw [h₁]
    positivity
  have heq : complexMGF L μ = complexMGF L ν := by
    ext z
    apply eqOn_complexMGF_of_mgf hmgf
    simp [hdomain]
  rw [Measure.ext_of_complexMGF_eq L.continuous.measurable.aemeasurable
    L.continuous.measurable.aemeasurable heq]

def gaussianShiftDensity {n : ℕ} (h x : Vec n) : ℝ :=
  Real.exp (inner ℝ h x - ‖h‖ ^ 2 / 2)

private theorem gaussianShiftDensity_integrable {n : ℕ} (h : Vec n) :
    Integrable (gaussianShiftDensity h) (stdGaussian (Vec n)) ∧
      Integrable (fun x => (gaussianShiftDensity h x) ^ 2) (stdGaussian (Vec n)) := by
  constructor
  · change Integrable (fun x => Real.exp (inner ℝ h x - ‖h‖ ^ 2 / 2)) (stdGaussian (Vec n))
    simp_rw [Real.exp_sub]
    exact (stdGaussian_integrable_exp h).div_const (Real.exp (‖h‖ ^ 2 / 2))
  · have hf (x : Vec n) : (gaussianShiftDensity h x) ^ 2 =
        Real.exp (inner ℝ ((2 : ℝ) • h) x) / Real.exp (‖h‖ ^ 2) := by
      unfold gaussianShiftDensity
      rw [pow_two, ← Real.exp_add, ← Real.exp_sub, real_inner_smul_left]
      congr 1
      ring
    simp_rw [hf]
    exact (stdGaussian_integrable_exp ((2 : ℝ) • h)).div_const (Real.exp (‖h‖ ^ 2))

private theorem gaussianShiftDensity_moments {n : ℕ} (h : Vec n) :
    (∫ x, gaussianShiftDensity h x ∂stdGaussian (Vec n)) = 1 ∧
      (∫ x, (gaussianShiftDensity h x) ^ 2 ∂stdGaussian (Vec n)) = Real.exp (‖h‖ ^ 2) := by
  constructor
  · simp_rw [gaussianShiftDensity, Real.exp_sub, integral_div]
    rw [stdGaussian_integral_exp, div_self (Real.exp_pos _).ne']
  · have hf (x : Vec n) : (gaussianShiftDensity h x) ^ 2 =
        Real.exp (inner ℝ ((2 : ℝ) • h) x) / Real.exp (‖h‖ ^ 2) := by
      unfold gaussianShiftDensity
      rw [pow_two, ← Real.exp_add, ← Real.exp_sub, real_inner_smul_left]
      congr 1
      ring
    simp_rw [hf, integral_div, stdGaussian_integral_exp, ← Real.exp_sub, norm_smul]
    norm_num
    ring

/-- Gaussian translations have a dimension-free modulus of continuity
uniformly over measurable events. -/
theorem stdGaussian_translate_mass_diff_le {n : ℕ} (h : Vec n) (E : Set (Vec n))
    (hE : MeasurableSet E) :
    |((stdGaussian (Vec n)).map (fun x => x + h)).real E - (stdGaussian (Vec n)).real E| ≤
      Real.sqrt (Real.exp (‖h‖ ^ 2) - 1) := by
  let γ := stdGaussian (Vec n)
  let ρ := gaussianShiftDensity h
  obtain ⟨hρ, hρ₂⟩ := gaussianShiftDensity_integrable h
  obtain ⟨hfirst, hsecond⟩ := gaussianShiftDensity_moments h
  have hmass : ((γ.map (fun x => x + h)).real E) = ∫ x in E, ρ x ∂γ := by
    rw [stdGaussian_translate_eq_tilt, measureReal_def, tilted_apply_eq_ofReal_integral' _ hE,
      ENNReal.toReal_ofReal]
    · simp_rw [ρ, gaussianShiftDensity, Real.exp_sub]
      dsimp [γ]
      rw [stdGaussian_integral_exp]
    · exact integral_nonneg fun _ => by positivity
  have hdiff (x : Vec n) : (ρ x - 1) ^ 2 = ρ x ^ 2 - 2 * ρ x + 1 := by ring
  have hsq : Integrable (fun x => (ρ x - 1) ^ 2) γ := by
    simp_rw [hdiff]
    exact (hρ₂.sub (hρ.const_mul 2)).add (integrable_const 1)
  have hL : MemLp (fun x => ρ x - 1) 2 γ :=
    (memLp_two_iff_integrable_sq (hρ.aestronglyMeasurable.sub aestronglyMeasurable_const)).mpr hsq
  let a := hL.toLp _
  let b := indicatorConstLp 2 hE (measure_ne_top γ E) (1 : ℝ)
  have haSq : ‖a‖ ^ 2 = Real.exp (‖h‖ ^ 2) - 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hrep : (∫ x, inner ℝ (a x) (a x) ∂γ) = ∫ x, (ρ x - 1) ^ 2 ∂γ := by
      apply integral_congr_ae
      filter_upwards [hL.coeFn_toLp] with x hx
      simp [a, hx, pow_two]
    rw [hrep]
    simp_rw [hdiff]
    have hi := integral_add (hρ₂.sub (hρ.const_mul 2)) (integrable_const (1 : ℝ))
    simp only [Pi.sub_apply] at hi
    change (∫ x, gaussianShiftDensity h x ^ 2 - 2 * gaussianShiftDensity h x + 1 ∂stdGaussian (Vec n)) = _
    rw [hi]
    have hj := integral_sub hρ₂ (hρ.const_mul (2 : ℝ))
    rw [hj, integral_const_mul, hfirst, hsecond]
    simp
    ring
  have ha : ‖a‖ = Real.sqrt (Real.exp (‖h‖ ^ 2) - 1) := by
    rw [← haSq, Real.sqrt_sq (norm_nonneg _)]
  have hb : ‖b‖ ≤ 1 := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
    apply Real.rpow_le_one (measureReal_nonneg)
      (((measureReal_mono (subset_univ E)).trans_eq (by simp)))
    positivity
  have hab : inner ℝ a b = ((γ.map (fun x => x + h)).real E - γ.real E) := by
    rw [L2.inner_def, hmass, ← show (∫ _x in E, (1 : ℝ) ∂γ) = γ.real E by simp,
      ← integral_sub hρ.integrableOn (integrable_const 1).integrableOn, ← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hE)
      (hμs := measure_ne_top γ E) (c := (1 : ℝ))] with x hx hx'
    by_cases he : x ∈ E <;> simp [a, b, hx, hx', he, ρ]
  rw [← hab, ← ha]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb)

/-- Translation by a bounded Gaussian shift preserves convergence
to zero of measurable event probabilities. -/
theorem stdGaussian_translate_small_mass {n : ℕ} (h : Vec n) (E : Set (Vec n))
    (hE : MeasurableSet E) :
    ((stdGaussian (Vec n)).map (fun x => x + h)).real E ≤
      Real.exp (‖h‖^2/2) * Real.sqrt ((stdGaussian (Vec n)).real E) := by
  let γ := stdGaussian (Vec n)
  let ρ := gaussianShiftDensity h
  obtain ⟨hρ, hρ₂⟩ := gaussianShiftDensity_integrable h
  have hm := (gaussianShiftDensity_moments h).2
  have hmass : (γ.map (fun x => x + h)).real E = ∫ x in E, ρ x ∂γ := by
    rw [stdGaussian_translate_eq_tilt, measureReal_def, tilted_apply_eq_ofReal_integral' _ hE,
      ENNReal.toReal_ofReal]
    · simp_rw [ρ, gaussianShiftDensity, Real.exp_sub]
      dsimp [γ]
      rw [stdGaussian_integral_exp]
    · exact integral_nonneg fun _ => by positivity
  have hL : MemLp ρ 2 γ := (memLp_two_iff_integrable_sq hρ.aestronglyMeasurable).mpr hρ₂
  let a := hL.toLp ρ
  let b := indicatorConstLp 2 hE (measure_ne_top γ E) (1 : ℝ)
  have haSq : ‖a‖^2 = Real.exp (‖h‖^2) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← hm]
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp] with x hx
    simp [a, hx, pow_two, ρ]
  have ha : ‖a‖ = Real.exp (‖h‖^2/2) := by
    have he : Real.exp (‖h‖^2/2)^2 = Real.exp (‖h‖^2) := by
      rw [pow_two (Real.exp _), ← Real.exp_add, show ‖h‖^2/2 + ‖h‖^2/2 = ‖h‖^2 by ring]
    exact le_antisymm (le_of_sq_le_sq (by rw [haSq, he]) (Real.exp_nonneg _))
      (le_of_sq_le_sq (by rw [haSq, he]) (norm_nonneg _))
  have hb : ‖b‖ = Real.sqrt (γ.real E) := by
    rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul, Real.sqrt_eq_rpow]
    norm_num
  have hab : inner ℝ a b = (γ.map (fun x => x + h)).real E := by
    rw [L2.inner_def, hmass, ← integral_indicator hE]
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hE)
      (hμs := measure_ne_top γ E) (c := (1 : ℝ))] with x hx hx'
    by_cases he : x ∈ E <;> simp [a, b, hx, hx', he]
  rw [← ha, ← hb, ← hab]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

end Diffuse
