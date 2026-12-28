module

public import Chord.PoissonMarkedWeight
public import Chord.PoissonLawExistence

@[expose] public section

/-! Thinning the intensity with retention probability equal to the
mark. The retained process has finite rate even when the original
intensity has infinite mass near zero. -/

open MeasureTheory Set
open ProbabilityTheory (poissonMeasure)
open scoped MeasureTheory NNReal ENNReal

namespace Chord

open IntensityApproximation

noncomputable def unroundedIntensity (ν : Measure ℝ) : Measure ℝ :=
  ν.withDensity (fun w => ENNReal.ofReal (1-w))

theorem poisson_thinning_intensity (ν : Measure ℝ)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) :
    unroundedIntensity ν+sizeWeighted ν = ν := by
  unfold unroundedIntensity sizeWeighted
  rw [← withDensity_add_left (by fun_prop)]
  have he : (fun w => ENNReal.ofReal (1-w)) + (fun w => ENNReal.ofReal w) =ᵐ[ν] 1 := by
    filter_upwards [hs] with w hw
    simp only [Pi.add_apply,Pi.one_apply]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hw.2) hw.1.le,sub_add_cancel,ENNReal.ofReal_one]
  rw [withDensity_congr_ae he,withDensity_one]

theorem poisson_thinning_mark_moments {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) :
    let x := moment ν
    let V := ∫ w, w^2 ∂ν
    (sizeWeighted ν).real univ = x ∧ moment (sizeWeighted ν) = V ∧
      moment (unroundedIntensity ν) = x-V := by
  have hnon := hs.mono (fun _ hw => hw.1.le)
  have hE : unroundedIntensity ν + sizeWeighted ν = ν := poisson_thinning_intensity ν hs
  have hξle : unroundedIntensity ν ≤ ν := by exact (Measure.le_add_right (le_rfl : unroundedIntensity ν ≤ unroundedIntensity ν)).trans_eq hE
  have hηle : sizeWeighted ν ≤ ν := by exact (Measure.le_add_left (le_rfl : sizeWeighted ν ≤ sizeWeighted ν)).trans_eq hE
  have hη : moment (sizeWeighted ν) = ∫ w, w^2 ∂ν := by
    unfold moment
    rw [sizeWeighted_integral ν hnon]
    simp only [pow_two]
  refine ⟨?_,hη,?_⟩
  · calc
      _ = ∫ w, (1 : ℝ) ∂sizeWeighted ν := by simp [integral_const]
      _ = _ := by rw [sizeWeighted_integral ν hnon]; simp [moment]
  · unfold moment
    have hh := integral_add_measure (hν.mono_measure hξle) (hν.mono_measure hηle)
    rw [hE] at hh
    change (∫ w, w ∂ν) = (∫ w, w ∂unroundedIntensity ν) + moment (sizeWeighted ν) at hh
    rw [hη] at hh
    linarith

theorem exists_poissonMarkJoint_of_intensity {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hP : PoissonSum P 1 ν id) (hx : 0 < moment ν) :
    ∃ (Q M : Measure ℝ) (_ : IsProbabilityMeasure Q) (_ : IsProbabilityMeasure M),
      let r := (moment ν).toNNReal
      let J := poissonMarkJoint Q M r
      Integrable (fun w : ℝ => w) Q ∧ Integrable (fun w : ℝ => w) M ∧
      (∀ᵐ w ∂M, w ∈ Ioc (0 : ℝ) 1) ∧
      moment Q = moment ν-(∫ w, w^2 ∂ν) ∧ moment M = (∫ w, w^2 ∂ν)/moment ν ∧
      J.map Prod.snd = P ∧ J.map Prod.fst = poissonMeasure r ∧
      (J.withDensity (fun z => (z.1 : ℝ≥0∞))).map Prod.snd = sizeWeighted P := by
  let η := sizeWeighted ν
  let ξ := unroundedIntensity ν
  let x := moment ν
  let V := ∫ w, w^2 ∂ν
  let r := x.toNNReal
  have hr : (r : ℝ≥0∞) = ENNReal.ofReal x := ENNReal.ofNNReal_toNNReal x
  have hE : ξ+η = ν := poisson_thinning_intensity ν hs
  have hξl : ξ ≤ ν := (Measure.le_add_right (le_rfl : ξ ≤ ξ)).trans_eq hE
  have hηl : η ≤ ν := (Measure.le_add_left (le_rfl : η ≤ η)).trans_eq hE
  have hξ : Integrable (fun w : ℝ => w) ξ := hν.mono_measure hξl
  have hη : Integrable (fun w : ℝ => w) η := hν.mono_measure hηl
  have hsξ : ∀ᵐ w ∂ξ, w ∈ Ioc (0 : ℝ) 1 := (ae_mono hξl) hs
  have hsη : ∀ᵐ w ∂η, w ∈ Ioc (0 : ℝ) 1 := (ae_mono hηl) hs
  let := sizeWeighted_finite (hs.mono fun _ h => h.1.le) hν
  obtain ⟨hηx,hηV,hξV⟩ := poisson_thinning_mark_moments hν hs
  have hηx' : η.real univ = x := hηx
  have hη₀ : η ≠ 0 := by
    intro h
    exact hx.ne' (hηx'.symm.trans (by simp [h,measureReal_def]))
  let M := normalizedMarks η
  let hMp := normalizedMarks_isProbability η hη₀
  let := hMp
  let R := compoundPoissonLaw r M
  have hR : PoissonSum R 1 η id := by
    have he := compoundPoissonLaw_poissonSum_of_finite η hη₀
      (hsη.mono fun _ h => show _ ∈ Icc (0 : ℝ) 1 from ⟨h.1.le,h.2⟩) (c := 1) zero_le_one
    simpa only [R,r,M,one_mul,hηx'] using he
  obtain ⟨Q,hQp,hQ⟩ := exists_PoissonSum_law zero_le_one hξ hsξ
  let := hQp
  have hQR := poissonSum_conv_intensity_add hξ hη (hsξ.mono fun _ h => h.1.le)
    (hsη.mono fun _ h => h.1.le) hQ hR
  have hPQR : Q ∗ R = P := by
    apply ext_of_laplace_eq hQR.2.1 hP.2.1
    intro n
    change (∫ w, Real.exp (-(n : ℝ)*id w) ∂(Q ∗ R)) = ∫ w, Real.exp (-(n : ℝ)*id w) ∂P
    rw [hQR.2.2 _ (Nat.cast_nonneg _),hP.2.2 _ (Nat.cast_nonneg _),hE]
  have hM : ∀ᵐ w ∂M, w ∈ Ioc (0 : ℝ) 1 := normalizedMarks_support η hsη
  have hiM : Integrable (fun w : ℝ => w) M :=
    (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
      (hM.mono fun _ h => h.1.le) (hM.mono fun _ h => h.2)
  have hiQ : Integrable (fun w : ℝ => w) Q := by
    apply ((poissonSum_exponential zero_le_one hξ hsξ hQ 1).1).mono_nonneg
      measurable_id.aestronglyMeasurable hQ.2.1
    exact ae_of_all _ fun y => by
      change y ≤ Real.exp (1*y)
      rw [one_mul]
      linarith only [Real.add_one_le_exp y]
  have hMQ : moment M = V/x := by
    unfold M moment
    rw [normalizedMarks_integral,hηx',show (∫ y, y ∂η) = V from hηV]
    ring
  have hP' := poisson_sizeWeighted_eq_conv zero_le_one hν hs hP
  have hMη : (r : ℝ≥0∞) • M = η := by
    unfold M normalizedMarks
    rw [smul_smul,hr,← hηx',ofReal_measureReal,ENNReal.mul_inv_cancel
      (fun h => hη₀ (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _),one_smul]
  refine ⟨Q,M,hQp,hMp,hiQ,hiM,hM,?_,hMQ,?_,poissonMarkJoint_map_fst Q M r,?_⟩
  · have hh := poissonSum_mean zero_le_one hξ hsξ hQ
    change moment Q = 1*moment ξ at hh
    rw [one_mul] at hh
    exact hh.trans hξV
  · exact (poissonMarkJoint_map_snd Q M r).trans hPQR
  · change ((poissonMarkJoint Q M r).withDensity (fun z => (z.1 : ℝ≥0∞))).map Prod.snd = _
    rw [poissonMarkJoint_weighted_map_snd Q M (hM.mono fun _ h => h.1.le) r]
    change (r : ℝ≥0∞) • ((Q ∗ R) ∗ M) = _
    rw [hPQR,← Measure.conv_smul_right,hMη,hP']
    simp [η]

end Chord
