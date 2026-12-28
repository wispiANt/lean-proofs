module

public import Chord.PoissonCutoffShift
public import Chord.PoissonLawExistence

@[expose] public section

/-! Splitting away jumps strictly above the cutoff, and rescaling the
remaining marks to unit range. -/

open MeasureTheory Set ProbabilityTheory
open scoped MeasureTheory NNReal ENNReal

namespace Chord

open IntensityApproximation

private theorem compoundPoissonLaw_cutoff_large_marks (P μ : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ᵐ y ∂P, 0 ≤ y) (hμ : ∀ᵐ y ∂μ, b < y) (r : ℝ≥0) :
    (P ∗ compoundPoissonLaw r μ).real (Iic b) = Real.exp (-r)*P.real (Iic b) := by
  have hzero (n : ℕ) (hn : n ≠ 0) : (P ∗ iidSumLaw n μ).real (Iic b) = 0 := by
    let T := Measure.pi (fun _ : Fin n => μ)
    have hsum : ∀ᵐ y ∂iidSumLaw n μ, b < y := by
      unfold iidSumLaw
      apply (ae_map_iff (measurable_iidSum n).aemeasurable (measurableSet_Ioi (a := b))).mpr
      have hall (i : Fin n) : ∀ᵐ y ∂T, b < y i :=
        (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae hμ
      filter_upwards [ae_all_iff.mpr hall] with y hy
      let i : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
      exact (hy i).trans_le (Finset.single_le_sum (fun j _ => hb.trans (hy j).le) (Finset.mem_univ i))
    rw [conv_cutoff_eq_integral_shift]
    have he : shiftedCutoff P b =ᵐ[iidSumLaw n μ] 0 := by
      filter_upwards [hsum] with w hw
      unfold shiftedCutoff
      have hr : P (Iic (b-w)) = 0 := by
        apply measure_mono_null (Iic_subset_Iio.mpr (sub_neg.mpr hw))
        change P {w | w < 0} = 0
        simpa only [not_le] using (ae_iff.mp hs)
      simp [measureReal_def,hr]
    rw [integral_congr_ae he]
    exact integral_zero _ _
  rw [conv_compoundPoissonLaw_cutoff,poissonAverage]
  rw [tsum_eq_single 0]
  · rw [iidSumLaw_zero,Measure.conv_dirac_zero,poissonMeasure_real_singleton]
    simp
  · intro n hn
    rw [hzero n hn,mul_zero]

theorem poisson_cutoff_split_large_marks {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hP : PoissonSum P 1 ν id) {b : ℝ} (hb : 0 < b) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ PoissonSum Q 1 (ν.restrict (Iic b)) id ∧
      P.real (Iic b) ≤ Real.exp (-moment (ν.restrict (Ioi b)))*Q.real (Iic b) := by
  let ξ := ν.restrict (Iic b)
  let η := ν.restrict (Ioi b)
  have hξ : Integrable (fun w : ℝ => w) ξ := hν.mono_measure Measure.restrict_le_self
  have hη : Integrable (fun w : ℝ => w) η := hν.mono_measure Measure.restrict_le_self
  have hsξ : ∀ᵐ w ∂ξ, w ∈ Ioc (0 : ℝ) 1 := ae_restrict_of_ae hs
  have hsη : ∀ᵐ w ∂η, w ∈ Ioc (0 : ℝ) 1 := ae_restrict_of_ae hs
  have hsum : ξ+η = ν := by simpa only [ξ,η,compl_Iic] using
    (Measure.restrict_add_restrict_compl (μ := ν) (measurableSet_Iic (a := b)))
  obtain ⟨Q,hQp,hQ⟩ := exists_PoissonSum_law zero_le_one hξ hsξ
  let := hQp
  refine ⟨Q,hQp,hQ,?_⟩
  by_cases hη₀ : η = 0
  · have he : ξ = ν := by simpa only [hη₀,add_zero] using hsum
    have heq : P = Q := by
      apply ext_of_laplace_eq hP.2.1 hQ.2.1
      intro n
      change (∫ y, Real.exp (-(n : ℝ)*id y) ∂P) = ∫ y, Real.exp (-(n : ℝ)*id y) ∂Q
      rw [hP.2.2 _ (Nat.cast_nonneg _),hQ.2.2 _ (Nat.cast_nonneg _),he]
    change P.real (Iic b) ≤ Real.exp (-moment η)*Q.real (Iic b)
    simp only [heq,hη₀,moment,integral_zero_measure,neg_zero,Real.exp_zero,one_mul,le_refl]
  · have : IsFiniteMeasure η := ⟨by
      dsimp [η]
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact hν.measure_gt_lt_top hb⟩
    let M := normalizedMarks η
    let := normalizedMarks_isProbability η hη₀
    let r := (η.real univ).toNNReal
    let R := compoundPoissonLaw r M
    have hR : PoissonSum R 1 η id := by
      simpa only [one_mul] using compoundPoissonLaw_poissonSum_of_finite η hη₀
        (hsη.mono fun _ h => show _ ∈ Icc (0 : ℝ) 1 from ⟨h.1.le,h.2⟩) (c := 1) zero_le_one
    have hQR := poissonSum_conv_intensity_add hξ hη (hsξ.mono fun _ h => h.1.le)
      (hsη.mono fun _ h => h.1.le) hQ hR
    have heq : P = Q ∗ R := by
      have : IsProbabilityMeasure (Q ∗ R) :=
        (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
          (fun y : ℝ × ℝ => y.1+y.2)).aemeasurable).mpr inferInstance
      apply ext_of_laplace_eq hP.2.1 hQR.2.1
      intro n
      change (∫ y, Real.exp (-(n : ℝ)*id y) ∂P) = ∫ y, Real.exp (-(n : ℝ)*id y) ∂(Q ∗ R)
      rw [hP.2.2 _ (Nat.cast_nonneg _),hQR.2.2 _ (Nat.cast_nonneg _),hsum]
    have hM : ∀ᵐ w ∂M, b < w :=
      normalizedMarks_support η (ae_restrict_mem measurableSet_Ioi)
    have hrl : moment η ≤ (r : ℝ) := by
      dsimp only [r]
      rw [Real.coe_toNNReal _ measureReal_nonneg]
      have hh := integral_mono_ae hη (integrable_const (1 : ℝ)) (hsη.mono fun _ h => h.2)
      simpa only [moment,integral_const,smul_eq_mul,mul_one] using hh
    change P.real (Iic b) ≤ Real.exp (-moment η)*Q.real (Iic b)
    rw [heq]
    change (Q ∗ compoundPoissonLaw r M).real (Iic b) ≤ _
    rw [compoundPoissonLaw_cutoff_large_marks Q M hb.le hQ.2.1 hM]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hrl)) measureReal_nonneg

end Chord
