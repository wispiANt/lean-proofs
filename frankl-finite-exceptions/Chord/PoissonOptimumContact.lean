module

public import Chord.PoissonCutoffShift
public import Chord.PoissonContact

@[expose] public section

/-! The truncated tests for a fixed-mean maximizer give a supporting
line at every allowed jump size, with contact almost everywhere. -/

open Filter MeasureTheory Set
open scoped MeasureTheory ENNReal Topology

namespace Chord

open IntensityApproximation

private theorem exch_moment {ξ η : Measure ℝ}
    (hξ : Integrable (fun w : ℝ => w) ξ) (hη : Integrable (fun w : ℝ => w) η)
    {w t : ℝ} (hw : 0 < w) (hη₀ : 0 < moment η) (ht : t ∈ Icc (0 : ℝ) 1) :
    moment (exchangedIntensity ξ η w (moment η/w) t) = moment (ξ+η) := by
  have hscale : Integrable (fun w : ℝ => w) (ENNReal.ofReal (1-t) • η) :=
    hη.smul_measure ENNReal.ofReal_ne_top
  have hatom : Integrable (fun w : ℝ => w) (ENNReal.ofReal (t*(moment η/w)) • Measure.dirac w) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold exchangedIntensity
  change (∫ z, z ∂_) = ∫ z, z ∂(ξ+η)
  rw [integral_add_measure (hξ.add_measure hscale) hatom,integral_add_measure hξ hscale,
    integral_add_measure hξ hη,integral_smul_measure,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
    ENNReal.toReal_ofReal (mul_nonneg ht.1 (div_nonneg hη₀.le hw.le))]
  simp only [smul_eq_mul]
  change _+(1-t)*moment η+t*(moment η/w)*w = _+moment η
  rw [mul_assoc t,div_mul_cancel₀ _ hw.ne']
  ring

theorem poisson_optimum_contact {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hS : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hpos : 0 < moment ν) {c b : ℝ} (hc : 0 < c) (hP : PoissonSum P c ν id)
    (hmax : ∀ (Q ζ : Measure ℝ), IsProbabilityMeasure Q →
      Integrable (fun w : ℝ => w) ζ → (∀ᵐ w ∂ζ, w ∈ Ioc (0 : ℝ) 1) →
      moment ζ = moment ν → PoissonSum Q c ζ id → Q.real (Iic b) ≤ P.real (Iic b)) :
    ∃ L : ℝ, (∀ w ∈ Ioc (0 : ℝ) 1, shiftedCutoff P b w ≤ P.real (Iic b)-L*w) ∧
      ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w := by
  let p := P.real (Iic b)
  have hp : p ∈ Icc (0 : ℝ) 1 := by
    simpa only [shiftedCutoff,sub_zero] using shiftedCutoff_mem_Icc P b 0
  apply poisson_contact_of_truncated_tests hν hS hpos (measurable_shiftedCutoff P b)
    (fun w _ => shiftedCutoff_mem_Icc P b w) hp
  intro n hn w hw
  let η := trim ν n
  let ξ := ν.restrict (Iic (cutoff n))
  have hsum : ξ+η = ν := by
    simpa only [ξ,η,trim,compl_Iic] using
      (Measure.restrict_add_restrict_compl (μ := ν) (measurableSet_Iic (a := cutoff n)))
  let := trim_finite hν n
  have hη : Integrable (fun w : ℝ => w) η := hν.mono_measure Measure.restrict_le_self
  have hξ : Integrable (fun w : ℝ => w) ξ := hν.mono_measure Measure.restrict_le_self
  have hsη : ∀ᵐ w ∂η, w ∈ Ioc (0 : ℝ) 1 := ae_restrict_of_ae hS
  have hsξ : ∀ᵐ w ∂ξ, w ∈ Ioc (0 : ℝ) 1 := ae_restrict_of_ae hS
  have hη₀ : η ≠ 0 := by
    intro he
    change 0 < moment η at hn
    simp [he,moment] at hn
  let a := moment η/w
  have ha : 0 ≤ a := div_nonneg hn.le hw.1.le
  obtain ⟨Q,hQ,hQ₀,hQP,hderiv⟩ := exists_exchangedPoissonLaw P ξ η hη₀
    hξ hη hsξ hsη hc.le ha hw (hsum.symm ▸ hP) (A := Iic b) measurableSet_Iic
  let := normalizedMarks_isProbability η hη₀
  rw [conv_dirac_cutoff_eq_shift, mul_assoc c a, mul_assoc c (η.real univ), mass_mul_normalized_conv_cutoff P η hη₀] at hderiv
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have htmax : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun t : ℝ => (Q t).real (Iic b)) 0 t ≤ 0 := by
    filter_upwards [hnear] with t ht
    let ζ := exchangedIntensity ξ η w a t
    have hζ : Integrable (fun w : ℝ => w) ζ :=
      (hξ.add_measure (hη.smul_measure ENNReal.ofReal_ne_top)).add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    have hsζ : ∀ᵐ w ∂ζ, w ∈ Ioc (0 : ℝ) 1 :=
      ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨hsξ,Measure.ae_smul_measure hsη _⟩,
        Measure.ae_smul_measure (by simpa using hw) _⟩
    have hm := exch_moment hξ hη hw.1 hn (Ioo_subset_Icc_self ht)
    rw [hsum] at hm
    have hle := hmax (Q t) ζ (hQ t) hζ hsζ hm (hQP t (Ioo_subset_Icc_self ht))
    rw [slope_def_field,sub_zero,hQ₀]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) ht.1.le
  have hs : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
  have hd := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  rw [hs] at hd
  have hineq := le_of_tendsto_of_tendsto hd tendsto_const_nhds htmax
  have hineq' : a*(shiftedCutoff P b w-p) ≤ ∫ v, shiftedCutoff P b v-p ∂η := by
    apply (mul_le_mul_iff_right₀ hc).mp
    exact sub_nonpos.mp hineq
  have hintegral : (∫ v, shiftedCutoff P b v-p ∂η) = -(∫ v, p-shiftedCutoff P b v ∂η) := by
    rw [← integral_neg]
    simp only [neg_sub]
  rw [hintegral] at hineq'
  have heq :
      p - (∫ v, p-shiftedCutoff P b v ∂η)/moment η*w =
      p + (-(∫ v, p-shiftedCutoff P b v ∂η))/a := by
    dsimp [a]
    field_simp [hn.ne',hw.1.ne']
    ring
  change shiftedCutoff P b w ≤ p - (∫ v, p-shiftedCutoff P b v ∂η)/moment η*w
  rw [heq]
  have hh : shiftedCutoff P b w-p ≤ (-(∫ v, p-shiftedCutoff P b v ∂η))/a := by
    apply (le_div_iff₀ (show 0 < a from div_pos hn hw.1)).mpr
    rw [mul_comm]
    exact hineq'
  linarith only [hh]

end Chord
