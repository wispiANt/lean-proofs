module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section

/-! The real exponential-kernel comparison used in Step 5 of §5.1. -/

open MeasureTheory ProbabilityTheory
open scoped Interval

noncomputable section

namespace Diffuse

def envelopeJumpKernel (s w : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, (1 - y) * Real.exp (s * y * w)

def poissonExponent (κ : Measure ℝ) (s : ℝ) : ℝ :=
  s ^ 2 * ∫ w, (∫ y in (0 : ℝ)..1, (1 - y) * Real.exp (s * y * w)) ∂κ

private theorem jumpKernel_nonneg (s w : ℝ) : 0 ≤ envelopeJumpKernel s w := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro y hy
  exact mul_nonneg (sub_nonneg.mpr hy.2) (Real.exp_nonneg _)

private theorem jumpKernel_le {s w w' : ℝ}
    (h : s * w ≤ s * w') : envelopeJumpKernel s w ≤ envelopeJumpKernel s w' := by
  have hc (z : ℝ) : Continuous (fun y : ℝ => (1 - y) * Real.exp (s * y * z)) := by fun_prop
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((hc w).intervalIntegrable _ _) ((hc w').intervalIntegrable _ _)
  intro y hy
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hy.2)
  apply Real.exp_le_exp.mpr
  simpa [mul_right_comm s] using (mul_le_mul_of_nonneg_right h hy.1)

private theorem jumpKernel_abs_le {s w : ℝ} (hw : |w| ≤ 1) :
    envelopeJumpKernel s w ≤ envelopeJumpKernel |s| 1 := by
  have hc (t z : ℝ) : Continuous (fun y : ℝ => (1 - y) * Real.exp (t * y * z)) := by fun_prop
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((hc s w).intervalIntegrable _ _) ((hc |s| 1).intervalIntegrable _ _)
  intro y hy
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hy.2)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |s * y * w| := le_abs_self _
    _ = |s| * y * |w| := by rw [abs_mul, abs_mul, abs_of_nonneg hy.1]
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg s) hy.1)

private theorem jumpKernel_integrable (κ : Measure ℝ) [IsFiniteMeasure κ] (s : ℝ)
    (hsupp : κ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : Integrable (envelopeJumpKernel s) κ := by
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => (1 - p.2) * Real.exp (s * p.2 * p.1)) :=
    (show Continuous _ by fun_prop).stronglyMeasurable
  have hkernel : StronglyMeasurable (envelopeJumpKernel s) := by
    change StronglyMeasurable (fun w : ℝ => ∫ y in (0 : ℝ)..1,
      (1 - y) * Real.exp (s * y * w))
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hm.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 1))
  apply (integrable_const (envelopeJumpKernel |s| 1)).mono' hkernel.aestronglyMeasurable
  filter_upwards [mem_ae_iff.2 hsupp] with w hw
  rw [Real.norm_of_nonneg (jumpKernel_nonneg _ _)]
  exact jumpKernel_abs_le (abs_le.mpr hw)

theorem poisson_jumpKernel_integrable (κ : Measure ℝ) [IsFiniteMeasure κ] (s : ℝ)
    (hsupp : κ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) : Integrable (envelopeJumpKernel s) κ :=
  jumpKernel_integrable κ s hsupp

/-- Exact integrated remainder of the exponential linear approximation. -/
theorem exp_remainder_integral (s : ℝ) :
    s ^ 2 * (∫ y in (0 : ℝ)..1, (1 - y) * Real.exp (s * y)) = Real.exp s - 1 - s := by
  have hderiv (y : ℝ) :
      HasDerivAt (fun y => Real.exp (s * y) * (1 + s * (1 - y)))
        (s ^ 2 * ((1 - y) * Real.exp (s * y))) y := by
    have hlin : HasDerivAt (fun x : ℝ => s * x) s y := hasDerivAt_const_mul s
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) y :=
      (hasDerivAt_id y).const_sub 1
    have hg : HasDerivAt (fun x : ℝ => 1 + s * (1 - x)) (-s) y := by
      simpa only [mul_neg, mul_one] using (hsub.const_mul s).const_add 1
    convert hlin.exp.mul hg using 1
    ring
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    ((by fun_prop : Continuous (fun y : ℝ => s ^ 2 * ((1 - y) * Real.exp (s * y)))).intervalIntegrable _ _)]
  simp
  ring

/-- The two-sided extremal exponent bound for a finite squared-jump measure.
The Gaussian mass at zero is included through the same continuous kernel. -/
theorem poissonExponent_tilt_envelope (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hsupp : κ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (s : ℝ) (hs : 0 ≤ s) :
    let V := (κ Set.univ).toReal
    poissonExponent κ s ≤ V * (Real.exp s - 1 - s) ∧
      V * (Real.exp (-s) - 1 + s) ≤ poissonExponent κ (-s) := by
  intro V
  have hae : ∀ᵐ w ∂κ, w ∈ Set.Icc (-1 : ℝ) 1 := mem_ae_iff.2 hsupp
  have hpos : (∫ w, envelopeJumpKernel s w ∂κ) ≤ V * envelopeJumpKernel s 1 := by
    rw [← show (∫ _w, envelopeJumpKernel s 1 ∂κ) = V * envelopeJumpKernel s 1 by rw [integral_const]; rfl]
    apply integral_mono_ae (jumpKernel_integrable κ s hsupp) (integrable_const _)
    filter_upwards [hae] with w hw
    exact jumpKernel_le (mul_le_mul_of_nonneg_left hw.2 hs)
  have hneg : V * envelopeJumpKernel (-s) 1 ≤ ∫ w, envelopeJumpKernel (-s) w ∂κ := by
    rw [← show (∫ _w, envelopeJumpKernel (-s) 1 ∂κ) = V * envelopeJumpKernel (-s) 1 by rw [integral_const]; rfl]
    apply integral_mono_ae (integrable_const _) (jumpKernel_integrable κ (-s) hsupp)
    filter_upwards [hae] with w hw
    exact jumpKernel_le (mul_le_mul_of_nonpos_left hw.2 (neg_nonpos.mpr hs))
  have hkernel (t : ℝ) : t ^ 2 * envelopeJumpKernel t 1 = Real.exp t - 1 - t := by
    simpa [envelopeJumpKernel] using exp_remainder_integral t
  constructor
  · change s ^ 2 * (∫ w, envelopeJumpKernel s w ∂κ) ≤ _
    rw [← hkernel, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hpos (sq_nonneg _)
  · change _ ≤ (-s) ^ 2 * (∫ w, envelopeJumpKernel (-s) w ∂κ)
    rw [← sub_neg_eq_add, ← hkernel, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hneg (sq_nonneg _)

private theorem jumpKernel_lt {s w w' : ℝ}
    (h : s * w < s * w') : envelopeJumpKernel s w < envelopeJumpKernel s w' := by
  unfold envelopeJumpKernel
  have hc (z : ℝ) : Continuous (fun y : ℝ => (1 - y) * Real.exp (s * y * z)) := by fun_prop
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (hc w).continuousOn (hc w').continuousOn
  · intro y hy
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hy.2)
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h.le hy.1.le])
  · refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact Real.exp_lt_exp.mpr (by nlinarith)

private theorem integral_lt_when_mass {κ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f κ) (hg : Integrable g κ) (hle : f ≤ᵐ[κ] g)
    (hlt : κ {w | f w < g w} ≠ 0) : (∫ w, f w ∂κ) < ∫ w, g w ∂κ := by
  rw [← sub_pos, ← integral_sub hg hf, integral_pos_iff_support_of_nonneg_ae
    (hle.mono fun _ => sub_nonneg.mpr) (hg.sub hf)]
  exact pos_iff_ne_zero.mpr (mt (measure_mono_null fun _ hw => (sub_pos.mpr hw).ne') hlt)

/-- Both exponent comparisons are strict whenever any jump mass is away
from the upper endpoint. This includes Gaussian mass at zero. -/
theorem poissonExponent_tilt_envelope_strict (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hsupp : κ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hne : κ ≠ (κ Set.univ) • Measure.dirac 1) (s : ℝ) (hs : 0 < s) :
    let V := (κ Set.univ).toReal
    poissonExponent κ s < V * (Real.exp s - 1 - s) ∧
      V * (Real.exp (-s) - 1 + s) < poissonExponent κ (-s) := by
  intro V
  have hae : ∀ᵐ w ∂κ, w ∈ Set.Icc (-1 : ℝ) 1 := mem_ae_iff.2 hsupp
  have hmass : κ {w : ℝ | w < 1} ≠ 0 := by
    intro hzero
    have hge : ∀ᵐ w ∂κ, (1 : ℝ) ≤ w := by
      rw [ae_iff]
      simpa only [not_le] using hzero
    have heq : (fun w : ℝ => w) =ᵐ[κ] fun _ => 1 := by
      filter_upwards [hae, hge] with w hw hge
      exact hw.2.antisymm hge
    apply hne
    rw [← Measure.map_const]
    exact Measure.map_id'.symm.trans (Measure.map_congr heq)
  have hpos : (∫ w, envelopeJumpKernel s w ∂κ) < V * envelopeJumpKernel s 1 := by
    rw [← show (∫ _w, envelopeJumpKernel s 1 ∂κ) = V * envelopeJumpKernel s 1 by rw [integral_const]; rfl]
    apply integral_lt_when_mass (jumpKernel_integrable κ s hsupp) (integrable_const _)
    · filter_upwards [hae] with w hw
      exact jumpKernel_le (mul_le_mul_of_nonneg_left hw.2 hs.le)
    · exact mt (measure_mono_null (s := {w : ℝ | w < 1}) fun w hw =>
        jumpKernel_lt (mul_lt_mul_of_pos_left (show w < 1 from hw) hs)) hmass
  have hneg : V * envelopeJumpKernel (-s) 1 < ∫ w, envelopeJumpKernel (-s) w ∂κ := by
    rw [← show (∫ _w, envelopeJumpKernel (-s) 1 ∂κ) = V * envelopeJumpKernel (-s) 1 by rw [integral_const]; rfl]
    apply integral_lt_when_mass (integrable_const _) (jumpKernel_integrable κ (-s) hsupp)
    · filter_upwards [hae] with w hw
      exact jumpKernel_le (mul_le_mul_of_nonpos_left hw.2 (neg_nonpos.mpr hs.le))
    · exact mt (measure_mono_null (s := {w : ℝ | w < 1}) fun w hw =>
        jumpKernel_lt (mul_lt_mul_of_neg_left (show w < 1 from hw) (neg_neg_of_pos hs))) hmass
  have hkernel (t : ℝ) : t ^ 2 * envelopeJumpKernel t 1 = Real.exp t - 1 - t := by
    simpa [envelopeJumpKernel] using exp_remainder_integral t
  constructor
  · change s ^ 2 * (∫ w, envelopeJumpKernel s w ∂κ) < _
    rw [← hkernel, ← mul_left_comm]
    exact mul_lt_mul_of_pos_left hpos (sq_pos_of_pos hs)
  · change _ < (-s) ^ 2 * (∫ w, envelopeJumpKernel (-s) w ∂κ)
    rw [← sub_neg_eq_add, ← hkernel, mul_left_comm]
    exact mul_lt_mul_of_pos_left hneg (sq_pos_of_ne_zero (neg_ne_zero.mpr hs.ne'))

/-- A uniform bound on the exponent close to zero, in terms of the total
squared-jump mass alone. It also bounds the exponent at negative tilts. -/
theorem poissonExponent_abs_bound (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hsupp : κ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (s : ℝ) :
    0 ≤ poissonExponent κ s ∧
      poissonExponent κ s ≤ s ^ 2 * ((κ Set.univ).toReal * (Real.exp |s| / 2)) := by
  change 0 ≤ s ^ 2 * (∫ w, envelopeJumpKernel s w ∂κ) ∧
    s ^ 2 * (∫ w, envelopeJumpKernel s w ∂κ) ≤ _
  refine ⟨mul_nonneg (sq_nonneg _) (integral_nonneg (jumpKernel_nonneg s)), ?_⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← show (∫ _w : ℝ, Real.exp |s| / 2 ∂κ) =
    (κ Set.univ).toReal * (Real.exp |s| / 2) by rw [integral_const]; rfl]
  apply integral_mono_ae (jumpKernel_integrable κ s hsupp) (integrable_const _)
  filter_upwards [mem_ae_iff.2 hsupp] with w hw
  have hc : Continuous (fun y : ℝ => (1 - y) * Real.exp (s * y * w)) := by fun_prop
  have hg : Continuous (fun y : ℝ => Real.exp |s| * (1 - y)) := by fun_prop
  have hf : (∫ y in (0 : ℝ)..1, 1 - y) = 1 / 2 := by
    change (∫ y in (0 : ℝ)..1, (fun _ : ℝ => 1) y - id y) = 1 / 2
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const]
    change (1 - 0) * 1 - (∫ y : ℝ in (0 : ℝ)..1, y) = 1 / 2
    rw [integral_id]
    norm_num
  rw [div_eq_mul_inv, ← one_div, ← hf, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)
  intro y hy
  rw [mul_comm (Real.exp |s|)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hy.2)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |s * y * w| := le_abs_self _
    _ = |s| * y * |w| := by rw [abs_mul, abs_mul, abs_of_nonneg hy.1]
    _ ≤ |s| * y := mul_le_of_le_one_right (mul_nonneg (abs_nonneg s) hy.1) (abs_le.mpr hw)
    _ ≤ |s| := mul_le_of_le_one_right (abs_nonneg _) hy.2

def IsJumpLaw (κ μ : Measure ℝ) : Prop :=
  ∀ s : ℝ, Integrable (fun z : ℝ => Real.exp (s * z)) μ ∧
    (∫ z, Real.exp (s * z) ∂μ) = Real.exp (poissonExponent κ s)

/-- The exponential moments appearing in (5.1) determine the law. -/
theorem jumpLaw_unique (κ μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsJumpLaw κ μ) (hν : IsJumpLaw κ ν) : μ = ν := by
  have hmgf : mgf id μ = mgf id ν := by
    ext s
    change (∫ z, Real.exp (s * z) ∂μ) = (∫ z, Real.exp (s * z) ∂ν)
    rw [(hμ s).2, (hν s).2]
  have hset : integrableExpSet id μ = Set.univ := by
    ext s
    exact iff_true_intro (hμ s).1
  have hcomplex : complexMGF id μ = complexMGF id ν := by
    ext z
    apply eqOn_complexMGF_of_mgf hmgf
    simp [hset]
  simpa using Measure.ext_of_complexMGF_eq (μ := μ) (μ' := ν)
    aemeasurable_id aemeasurable_id hcomplex

end Diffuse
