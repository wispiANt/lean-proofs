module

public import Chord.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The one-trial law used to approximate a Poisson sum. A scaled finite
intensity on [0,1] gives the jump component. The remaining mass sits at zero. -/

open MeasureTheory

namespace Chord

noncomputable def rareJump (η : Measure ℝ) (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • η + ENNReal.ofReal (1 - p * η.real Set.univ) • Measure.dirac 0

variable {η : Measure ℝ}

theorem rareJump_probability [IsFiniteMeasure η] {p : ℝ}
    (hp : 0 ≤ p) (hm : p * η.real Set.univ ≤ 1) :
    IsProbabilityMeasure (rareJump η p) := by
  refine ⟨?_⟩
  rw [rareJump, add_apply, smul_apply,
    smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, smul_eq_mul,
    mul_one]
  have he : η Set.univ = ENNReal.ofReal (η.real Set.univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top η _)).symm
  have hnonneg : 0 ≤ p * η.real Set.univ := mul_nonneg hp ENNReal.toReal_nonneg
  rw [he, ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_add hnonneg (sub_nonneg.mpr hm)]
  rw [show p * η.real Set.univ + (1 - p * η.real Set.univ) = 1 by ring, ENNReal.ofReal_one]

theorem rareJump_supported (p : ℝ) (hs : ∀ᵐ w ∂η, w ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ w ∂rareJump η p, w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rareJump, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure hs _, Measure.ae_smul_measure ?_ _⟩
  simp [ae_dirac_eq]

theorem rareJump_integral [IsFiniteMeasure η] {p : ℝ}
    (hp : 0 ≤ p) (hm : p * η.real Set.univ ≤ 1)
    {f : ℝ → ℝ} (hf : Integrable f η) :
    (∫ x, f x ∂rareJump η p) =
      p * (∫ x, f x ∂η) + (1 - p * η.real Set.univ) * f 0 := by
  rw [rareJump, integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp) : Integrable f (Measure.dirac (0 : ℝ))).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hm), smul_eq_mul]

/-- This integrability also holds when the intensity is infinite. -/
theorem exp_deficit_integrable (hw : Integrable (fun w : ℝ => w) η)
    (hs : ∀ᵐ w ∂η, 0 ≤ w) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun w => Real.exp (-t * w) - 1) η := by
  apply (hw.const_mul t).mono (by fun_prop)
  filter_upwards [hs] with w h
  have hle : Real.exp (-t * w) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) h)
  have hlow := Real.add_one_le_exp (-t * w)
  simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht h),
    abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

theorem rareJump_laplace [IsFiniteMeasure η] {p : ℝ}
    (hp : 0 ≤ p) (hm : p * η.real Set.univ ≤ 1) (hs : ∀ᵐ w ∂η, 0 ≤ w)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ w, Real.exp (-t * w) ∂rareJump η p) =
      1 + p * ∫ w, Real.exp (-t * w) - 1 ∂η := by
  have hf : Integrable (fun w : ℝ => Real.exp (-t * w)) η := by
    apply (integrable_const (1 : ℝ)).mono_nonneg (by fun_prop)
    · exact ae_of_all _ fun _ => (Real.exp_pos _).le
    · filter_upwards [hs] with w h
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) h)
  rw [rareJump_integral hp hm hf, integral_sub hf (integrable_const _), integral_const]
  simp only [mul_zero, Real.exp_zero, mul_one, smul_eq_mul]
  ring

end Chord
