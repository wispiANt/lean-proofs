module

public import Chord.PoissonCrossingMarginal
public import Chord.PoissonTiltLimit

@[expose] public section

/-! The auxiliary centered exponent lies between the actual centered
exponent and the Poisson benchmark on each side of zero. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace Chord

noncomputable def poissonCenteredExponent (ν : Measure ℝ) (s : ℝ) : ℝ :=
  (∫ w, Real.exp (s*w)-1 ∂ν)-s*(∫ w, w ∂ν)

noncomputable def poissonBenchmarkExponent (ν : Measure ℝ) (s : ℝ) : ℝ :=
  (∫ w, w^2 ∂ν)*(Real.exp s-1-s)

noncomputable def poissonPrimitiveDeriv (P ν : Measure ℝ) (b L s : ℝ) : ℝ :=
  (1-Real.exp (-s))*(∫ y, Real.exp (s*(y.2-b+y.1)) ∂poissonCrossing P ν b)/L

noncomputable def poissonTiltPrimitive (P ν : Measure ℝ) (b L s : ℝ) : ℝ :=
  ∫ t in 0..s, poissonPrimitiveDeriv P ν b L t

theorem continuous_poissonPrimitiveDeriv {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (b L : ℝ) :
    Continuous (poissonPrimitiveDeriv P ν b L) := by
  let M := poissonCrossing P ν b
  let U (y : ℝ × ℝ) := y.2-b+y.1
  let := poissonCrossing_finite (P := P) hν (hs.mono fun _ h => h.1.le) b
  have hU : Measurable U := by dsimp [U]; fun_prop
  have hB : ∀ᵐ y ∂M, |U y| ≤ 1 := by
    filter_upwards [poissonCrossing_overshoot_bounds (P := P) hs b] with y hy
    exact (abs_of_pos hy.1).trans_le (hy.2.1.trans hy.2.2)
  have hC : Continuous (mgf U M) := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_mgf_of_ae_bounded hU.aemeasurable hB s).continuousAt
  exact ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul hC).div_const L

theorem hasDerivAt_poissonTiltPrimitive {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (b L s : ℝ) :
    HasDerivAt (poissonTiltPrimitive P ν b L) (poissonPrimitiveDeriv P ν b L s) s := by
  have h := continuous_poissonPrimitiveDeriv (P := P) hν hs b L
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 s)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem hasDerivAt_poissonCenteredExponent {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    HasDerivAt (poissonCenteredExponent ν) (∫ w, w*(Real.exp (s*w)-1) ∂ν) s := by
  have hS : ∀ᵐ w ∂ν, w ∈ Icc (0 : ℝ) 1 := hs.mono fun _ h => ⟨h.1.le,h.2⟩
  have hLeft : HasDerivAt (fun t : ℝ => ∫ w, Real.exp (t*w)-1 ∂ν)
      (∫ w, w*Real.exp (s*w) ∂ν) s := hasDerivAt_poisson_exponent hν hS s
  have hRight : HasDerivAt (fun t : ℝ => t*(∫ w, w ∂ν)) (∫ w, w ∂ν) s := by
    simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const (∫ w, w ∂ν)
  have hInt : Integrable (fun w => w*Real.exp (s*w)) ν := by
    apply (hν.const_mul (Real.exp |s|)).mono_nonneg (by fun_prop)
      (hs.mono fun w hw => mul_nonneg hw.1.le (Real.exp_pos _).le)
    filter_upwards [hs] with w hw
    have he : Real.exp (s*w) ≤ Real.exp |s| := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right (le_abs_self s) hw.1.le).trans
        (by simpa using mul_le_mul_of_nonneg_left hw.2 (abs_nonneg s))
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left he hw.1.le
  have he : (∫ w, w*(Real.exp (s*w)-1) ∂ν) = (∫ w, w*Real.exp (s*w) ∂ν)-(∫ w, w ∂ν) := by
    simp only [mul_sub,mul_one]
    exact integral_sub hInt hν
  rw [he]
  exact hLeft.sub hRight

theorem hasDerivAt_poissonBenchmarkExponent (ν : Measure ℝ) (s : ℝ) :
    HasDerivAt (poissonBenchmarkExponent ν) ((∫ w, w^2 ∂ν)*(Real.exp s-1)) s := by
  have h := (((Real.hasDerivAt_exp s).sub_const 1).sub (hasDerivAt_id s)).const_mul (∫ w, w^2 ∂ν)
  exact h

theorem poissonTiltPrimitive_compare {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) {b L : ℝ}
    (hL : 0 < L) (hcontact : ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w)
    (hn : ¬ ∀ᵐ w ∂ν, w = 1) :
    let K := poissonTiltPrimitive P ν b L
    let M := poissonCenteredExponent ν
    let U := poissonBenchmarkExponent ν
    (∀ s > 0, K s < M s ∧ K s ≤ U s) ∧ (∀ s < 0, M s < K s ∧ U s ≤ K s) := by
  intro K M U
  have hK (s : ℝ) := hasDerivAt_poissonTiltPrimitive (P := P) hν hs b L s
  have hM (s : ℝ) := hasDerivAt_poissonCenteredExponent hν hs s
  have hU (s : ℝ) := hasDerivAt_poissonBenchmarkExponent ν s
  have h0M : M 0-K 0 = 0 := by simp [M,K,poissonCenteredExponent,poissonTiltPrimitive]
  have h0U : U 0-K 0 = 0 := by simp [U,K,poissonBenchmarkExponent,poissonTiltPrimitive]
  have hmonU : Monotone (U-K) := by
    apply monotone_of_deriv_nonneg (fun s => ((hU s).sub (hK s)).differentiableAt)
    intro s
    rw [((hU s).sub (hK s)).deriv,sub_nonneg]
    exact (poissonCrossing_derivative_comparisons hν hs hL hcontact s).2.1
  have hp (s : ℝ) (hs₀ : s ≠ 0) : 0 < deriv (M-K) s := by
    rw [((hM s).sub (hK s)).deriv,sub_pos]
    exact (poissonCrossing_derivative_comparisons hν hs hL hcontact s).2.2 hn hs₀
  have hmonPos : StrictMonoOn (M-K) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun s _ => ((hM s).sub (hK s)).continuousAt.continuousWithinAt
    · intro s hs₀
      rw [interior_Ici] at hs₀
      exact hp s (show 0 < s from hs₀).ne'
  have hmonNeg : StrictMonoOn (M-K) (Iic 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _)
    · exact fun s _ => ((hM s).sub (hK s)).continuousAt.continuousWithinAt
    · intro s hs₀
      rw [interior_Iic] at hs₀
      exact hp s (show s < 0 from hs₀).ne
  constructor
  · intro s h
    exact ⟨sub_pos.mp (h0M ▸ hmonPos (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h),
      sub_nonneg.mp (h0U ▸ hmonU h.le)⟩
  · intro s h
    exact ⟨sub_neg.mp (h0M ▸ hmonNeg (mem_Iic.mpr h.le) (mem_Iic.mpr le_rfl) h),
      sub_nonpos.mp (h0U ▸ hmonU h.le)⟩

end Chord
