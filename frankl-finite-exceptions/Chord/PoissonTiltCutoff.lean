module

public import Chord.PoissonTiltIntensity
public import Chord.PoissonSizeBias

@[expose] public section

/-! The derivative of the tilted Poisson cutoff is the integral of the
loss on shifting the cutoff by a single jump. -/

open MeasureTheory ProbabilityTheory Set Filter

namespace Chord

noncomputable def poissonTiltCutoff (P : Measure ℝ) (b s : ℝ) : ℝ :=
  (P.tilted (fun x : ℝ => s*x)).real (Iic b)

theorem poissonTiltCutoff_eq (P : Measure ℝ) (b s : ℝ) :
    poissonTiltCutoff P b s = mgf id (P.restrict (Iic b)) s / mgf id P s := by
  have hn : 0 ≤ ∫ x in Iic b, Real.exp (s*x)/(∫ w, Real.exp (s*w) ∂P) ∂P :=
    integral_nonneg fun _ => div_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ => (Real.exp_pos _).le)
  rw [poissonTiltCutoff,measureReal_def,tilted_apply_eq_ofReal_integral' _ measurableSet_Iic,
    ENNReal.toReal_ofReal hn,integral_div]
  rfl

theorem hasDerivAt_poissonTiltCutoff {P ν : Measure ℝ} [IsProbabilityMeasure P] {c : ℝ}
    (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id) (b s : ℝ) :
    HasDerivAt (poissonTiltCutoff P b)
      (-(c*∫ w, w*(poissonTiltCutoff P b s-shiftedCutoff (P.tilted (fun x : ℝ => s*x)) b w)
        ∂poissonTiltIntensity ν s)) s := by
  let Q := P.tilted (fun x : ℝ => s*x)
  let η := poissonTiltIntensity ν s
  obtain ⟨hQ,hQlaw⟩ := poissonSum_tilted hc hν hs hP s
  let := hQ
  have hη : Integrable (fun w : ℝ => w) η := poissonTiltIntensity_integrable hν hs s
  have hsη : ∀ᵐ w ∂η, w ∈ Ioc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le hs
  have hU (R : Measure ℝ) (hR : R ≤ P) : integrableExpSet id R = univ := by
    apply eq_univ_of_forall
    intro t
    exact (poissonSum_exponential hc hν hs hP t).1.mono_measure hR
  have hM := hasDerivAt_mgf (X := id) (μ := P) (t := s) (by simp [hU P le_rfl])
  have hA := hasDerivAt_mgf (X := id) (μ := P.restrict (Iic b)) (t := s)
    (by simp [hU (P.restrict (Iic b)) Measure.restrict_le_self])
  have hI : Integrable (fun x : ℝ => Real.exp (s*x)) P := (poissonSum_exponential hc hν hs hP s).1
  have hden : 0 < mgf id P s := mgf_pos hI
  have h := hA.div hM hden.ne'
  have hN : (∫ x in Iic b, x ∂Q) =
      (∫ x in Iic b, x*Real.exp (s*x) ∂P)/mgf id P s := by
    rw [setIntegral_tilted' _ _ measurableSet_Iic]
    simp_rw [smul_eq_mul,div_mul_eq_mul_div,mul_comm (Real.exp (_ * _))]
    rw [integral_div]
    rfl
  have hMean : (∫ x, x ∂Q) = (∫ x, x*Real.exp (s*x) ∂P)/mgf id P s := by
    rw [integral_tilted]
    simp_rw [smul_eq_mul,div_mul_eq_mul_div,mul_comm (Real.exp (_ * _))]
    rw [integral_div]
    rfl
  have hShift := poisson_cutoff_shift_integral hc hη hsη hQlaw (b := b)
  have hShift' := poissonSum_mean hc hη hsη hQlaw
  have hProd : Integrable (fun w => w*shiftedCutoff Q b w) η := by
    apply hη.mono_nonneg (by
      exact (measurable_id.mul (measurable_shiftedCutoff Q b)).aestronglyMeasurable)
    · filter_upwards [hsη] with w hw
      exact mul_nonneg hw.1.le (shiftedCutoff_mem_Icc Q b w).1
    · filter_upwards [hsη] with w hw
      exact mul_le_of_le_one_right hw.1.le (shiftedCutoff_mem_Icc Q b w).2
  have he (w : ℝ) : w*(poissonTiltCutoff P b s-shiftedCutoff Q b w) =
      poissonTiltCutoff P b s*w-w*shiftedCutoff Q b w := by ring
  have hRhs : -(c*∫ w, w*(poissonTiltCutoff P b s-shiftedCutoff Q b w) ∂η) =
      (∫ x in Iic b, x ∂Q)-poissonTiltCutoff P b s*(∫ x, x ∂Q) := by
    simp_rw [he]
    rw [integral_sub (hη.const_mul _) hProd,integral_const_mul,hShift,hShift']
    ring
  convert h using 1
  · funext t
    exact poissonTiltCutoff_eq P b t
  · rw [hRhs,hN,hMean,poissonTiltCutoff_eq]
    simp only [id_eq]
    field_simp [hden.ne']
    simp_rw [show ∀ x : ℝ, x*s = s*x from fun x => mul_comm x s]
    ring

end Chord
