module

public import Chord.PoissonOptimumContact

@[expose] public section

/-! Change the mean on both sides by scaling a positive finite
truncation. The remaining intensity may have infinite mass. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Chord

open IntensityApproximation

theorem poisson_mean_two_sided_variation {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hpos : 0 < moment ν) {c b L : ℝ} (hc : 0 < c) (hP : PoissonSum P c ν id)
    (hC : ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w) :
    ∃ a > (0 : ℝ), ∃ (Fminus Fplus : ℝ → ℝ),
      Fminus 0 = P.real (Iic b) ∧ Fplus 0 = P.real (Iic b) ∧
      HasDerivWithinAt Fminus (L*a) (Ici 0) 0 ∧ HasDerivWithinAt Fplus (-L*a) (Ici 0) 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ (Qminus Qplus ζminus ζplus : Measure ℝ),
        IsProbabilityMeasure Qminus ∧ IsProbabilityMeasure Qplus ∧
        Integrable (fun w : ℝ => w) ζminus ∧ Integrable (fun w : ℝ => w) ζplus ∧
        (∀ᵐ w ∂ζminus, w ∈ Ioc (0 : ℝ) 1) ∧ (∀ᵐ w ∂ζplus, w ∈ Ioc (0 : ℝ) 1) ∧
        c*moment ζminus = c*moment ν-a*t ∧ c*moment ζplus = c*moment ν+a*t ∧
        PoissonSum Qminus c ζminus id ∧ PoissonSum Qplus c ζplus id ∧
        Qminus.real (Iic b) = Fminus t ∧ Qplus.real (Iic b) = Fplus t := by
  have hl : Tendsto (fun n => moment (trim ν n)) atTop (𝓝 (moment ν)) :=
    tendsto_integral_trim (hs.mono fun _ h => h.1) hν
  obtain ⟨n,hn⟩ := (hl.eventually (Ioi_mem_nhds hpos)).exists
  let η := trim ν n
  let ξ := ν.restrict (Iic (cutoff n))
  let a := c*moment η
  have ha : 0 < a := mul_pos hc hn
  let := trim_finite hν n
  have hη₀ : η ≠ 0 := by
    intro he
    have h : 0 < moment η := hn
    simp [he,moment] at h
  let := normalizedMarks_isProbability η hη₀
  have hsum : ξ+η = ν := by
    simpa only [ξ,η,trim,compl_Iic] using
      (Measure.restrict_add_restrict_compl (μ := ν) (measurableSet_Iic (a := cutoff n)))
  have hξ : Integrable (fun w : ℝ => w) ξ := hν.mono_measure Measure.restrict_le_self
  have hη : Integrable (fun w : ℝ => w) η := hν.mono_measure Measure.restrict_le_self
  have hsξ : ∀ᵐ w ∂ξ, w ∈ Ioc (0 : ℝ) 1 := ae_restrict_of_ae hs
  have hsη : ∀ᵐ w ∂η, w ∈ Ioc (0 : ℝ) 1 := ae_restrict_of_ae hs
  obtain ⟨Qm,hQm,hQm0,hQmlaw,hdm⟩ := exists_exchangedPoissonLaw P ξ η hη₀
    hξ hη hsξ hsη hc.le (a := 0) le_rfl (w := 1) ⟨zero_lt_one,le_rfl⟩
    (hsum.symm ▸ hP) (A := Iic b) measurableSet_Iic
  let M := normalizedMarks η
  have hM : ∀ᵐ w ∂M, 0 ≤ w := Measure.ae_smul_measure (hsη.mono fun _ h => h.1.le) _
  have hZ : compoundPoissonLaw 0 M = Measure.dirac 0 := by
    apply ext_of_laplace_eq (compoundPoissonLaw_nonneg 0 M hM) (by simp)
    intro k
    rw [laplace_compoundPoissonLaw 0 M hM (t := (k : ℝ)) (Nat.cast_nonneg k)]
    simp [laplace]
  let Qp (t : ℝ) := P ∗ compoundPoissonLaw ((c*η.real univ)*t).toNNReal M
  have hQp (t : ℝ) : IsProbabilityMeasure (Qp t) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun y : ℝ × ℝ => y.1+y.2)).aemeasurable).mpr inferInstance
  have hQp0 : Qp 0 = P := by simp [Qp,hZ,Measure.conv_dirac_zero]
  have hdp : HasDerivWithinAt (fun t : ℝ => (Qp t).real (Iic b))
      ((c*η.real univ)*((P ∗ M).real (Iic b)-P.real (Iic b))) (Ici 0) 0 := by
    have hD := hasDerivWithinAt_cutoff_of_signed_variation P M M (a := 0) (A := Iic b)
      le_rfl (mul_nonneg hc.le measureReal_nonneg) measurableSet_Iic Qp
      (by rw [hQp0])
      (Eventually.of_forall fun t => ⟨P,inferInstance,by simp [hZ,Measure.conv_dirac_zero],rfl⟩)
    simpa only [zero_mul,sub_zero] using hD
  have hShift : η.real univ*((P ∗ M).real (Iic b)-P.real (Iic b)) = -(L*moment η) := by
    rw [mass_mul_normalized_conv_cutoff P η hη₀]
    have he : (∫ w, shiftedCutoff P b w-P.real (Iic b) ∂η) = ∫ w, -(L*w) ∂η := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := Ioi (cutoff n)) hC] with w hw
      rw [hw]
      ring
    rw [he,integral_neg,integral_const_mul]
    rfl
  let Fm (t : ℝ) := (Qm t).real (Iic b)
  let Fp (t : ℝ) := (Qp t).real (Iic b)
  refine ⟨a,ha,Fm,Fp,?_,?_,?_,?_,?_⟩
  · change (Qm 0).real (Iic b) = _
    rw [hQm0]
  · change (Qp 0).real (Iic b) = _
    rw [hQp0]
  · change HasDerivWithinAt Fm
      (c*0*((P ∗ Measure.dirac 1).real (Iic b)-P.real (Iic b)) -
        (c*η.real univ)*((P ∗ M).real (Iic b)-P.real (Iic b))) (Ici 0) 0 at hdm
    rw [mul_zero,zero_mul,zero_sub,mul_assoc c,hShift] at hdm
    convert hdm using 1
    dsimp only [a]
    ring
  · rw [mul_assoc c,hShift] at hdp
    convert hdp using 1
    dsimp only [a]
    ring
  · intro t ht
    let ζm := ξ+ENNReal.ofReal (1-t) • η
    let ζp := ν+ENNReal.ofReal t • η
    have hζm : Integrable (fun w : ℝ => w) ζm :=
      hξ.add_measure (hη.smul_measure ENNReal.ofReal_ne_top)
    have hζp : Integrable (fun w : ℝ => w) ζp :=
      hν.add_measure (hη.smul_measure ENNReal.ofReal_ne_top)
    have hsζm : ∀ᵐ w ∂ζm, w ∈ Ioc (0 : ℝ) 1 :=
      ae_add_measure_iff.mpr ⟨hsξ,Measure.ae_smul_measure hsη _⟩
    have hsζp : ∀ᵐ w ∂ζp, w ∈ Ioc (0 : ℝ) 1 :=
      ae_add_measure_iff.mpr ⟨hs,Measure.ae_smul_measure hsη _⟩
    have hMm : c*moment ζm = c*moment ν-a*t := by
      rw [← hsum]
      change c*(∫ w, w ∂ζm) = c*(∫ w, w ∂(ξ+η))-a*t
      rw [show ζm = ξ+ENNReal.ofReal (1-t) • η from rfl, integral_add_measure hξ
        (hη.smul_measure ENNReal.ofReal_ne_top),integral_add_measure hξ hη,
        integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),smul_eq_mul]
      dsimp only [a,moment]
      ring
    have hMp : c*moment ζp = c*moment ν+a*t := by
      change c*(∫ w, w ∂ζp) = c*(∫ w, w ∂ν)+a*t
      rw [show ζp = ν+ENNReal.ofReal t • η from rfl,integral_add_measure hν
        (hη.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
        ENNReal.toReal_ofReal ht.1,smul_eq_mul]
      dsimp only [a,moment]
      ring
    have hLm : PoissonSum (Qm t) c ζm id := by simpa [exchangedIntensity,ζm] using hQmlaw t ht
    have hfinite : PoissonSum (compoundPoissonLaw ((c*η.real univ)*t).toNNReal M)
        c (ENNReal.ofReal t • η) id := by
      rw [mul_comm _ t]
      exact compoundPoissonLaw_poissonSum_scaledFinite η hη₀ (hsη.mono fun _ h => ⟨h.1.le,h.2⟩) hc.le ht.1
    have hLp : PoissonSum (Qp t) c ζp id := poissonSum_conv_intensity_add hν
      (hη.smul_measure ENNReal.ofReal_ne_top) (hs.mono fun _ h => h.1.le)
      (Measure.ae_smul_measure (hsη.mono fun _ h => h.1.le) _) hP hfinite
    exact ⟨Qm t,Qp t,ζm,ζp,hQm t,hQp t,hζm,hζp,hsζm,hsζp,hMm,hMp,hLm,hLp,rfl,rfl⟩

end Chord
