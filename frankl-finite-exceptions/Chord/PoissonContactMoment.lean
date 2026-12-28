module

public import Chord.PoissonSizeBias
public import Chord.PoissonCutoffShift

@[expose] public section

/-! The size-biased shift identity at contact gives the centered
cutoff moment and positivity of the supporting slope. -/

open MeasureTheory ProbabilityTheory Set

namespace Chord

theorem poisson_contact_moment {P ν : Measure ℝ} [IsProbabilityMeasure P]
    {c b L : ℝ} (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id)
    (hC : ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w) :
    let x := c*(∫ w, w ∂ν)
    let V := c*(∫ w, w^2 ∂ν)
    let p := P.real (Iic b)
    (∫ y in Iic b, y ∂P) = x*p-L*V ∧ (x-b)*p ≤ L*V := by
  intro x V p
  have hνsq : Integrable (fun w : ℝ => w^2) ν := by
    exact hν.mono_nonneg (by fun_prop) (ae_of_all _ fun _ => sq_nonneg _)
      (hs.mono fun _ hw => by simpa [pow_two] using mul_le_mul_of_nonneg_left hw.2 hw.1.le)
  have h : (∫ y in Iic b, y ∂P) = x*p-L*V := by
    rw [poisson_cutoff_shift_integral hc hν hs hP]
    have he : (∫ w, w*shiftedCutoff P b w ∂ν) = ∫ w, p*w-L*w^2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [hC] with w h
      rw [h]
      change w*(p-L*w) = _
      ring
    rw [he,integral_sub (hν.const_mul p) (hνsq.const_mul L),integral_const_mul,integral_const_mul]
    dsimp [x,V]
    ring
  have hi : Integrable (fun y : ℝ => y) P := by
    apply ((poissonSum_exponential hc hν hs hP 1).1).mono_nonneg measurable_id.aestronglyMeasurable hP.2.1
    exact ae_of_all _ fun y => by
      rw [one_mul]
      change y ≤ Real.exp y
      linarith only [Real.add_one_le_exp y]
  have hle : (∫ y in Iic b, y ∂P) ≤ b*p := by
    rw [show b*p = ∫ _ : ℝ in Iic b, b ∂P by rw [setIntegral_const,smul_eq_mul,mul_comm]]
    apply integral_mono_ae hi.integrableOn (integrable_const _)
    filter_upwards [ae_restrict_mem (μ := P) (s := Iic b) measurableSet_Iic] with y hy
    exact hy
  refine ⟨h,?_⟩
  rw [h] at hle
  linarith only [hle,sub_mul x b p]

theorem poisson_contact_slope_pos {P ν : Measure ℝ} [IsProbabilityMeasure P]
    {c b L : ℝ} (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id)
    (hC : ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w)
    (hb : b < c*(∫ w, w ∂ν)) (hp : 0 < P.real (Iic b)) :
    0 < L ∧ 0 < c*(∫ w, w^2 ∂ν) := by
  have h := (mul_pos (sub_pos.mpr hb) hp).trans_le (poisson_contact_moment hc hν hs hP hC).2
  have hV : 0 ≤ c*(∫ w, w^2 ∂ν) := mul_nonneg hc (integral_nonneg fun _ => sq_nonneg _)
  have hL := pos_of_mul_pos_left h hV
  exact ⟨hL,pos_of_mul_pos_right h hL.le⟩

end Chord
