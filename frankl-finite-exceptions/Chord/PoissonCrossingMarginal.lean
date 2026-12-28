module

public import Chord.PoissonCrossing
public import Chord.TiltSecant
public import Chord.PoissonExponentDerivative

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory

namespace Chord

theorem poissonCrossing_integral_fst_of_contact {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, 0 ≤ w) {b L : ℝ}
    (hcontact : ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w)
    (f : ℝ → ℝ) (hf : Integrable f (sizeWeighted ν)) :
    (∫ y, f y.1 ∂poissonCrossing P ν b) = L*(∫ w, w^2*f w ∂ν) := by
  let N := sizeWeighted ν
  let A := poissonCrossingSet b
  let := sizeWeighted_finite hs hν
  have hA := measurableSet_poissonCrossingSet b
  have hI' := hf.mul_prod (integrable_const (μ := P) (1 : ℝ))
  have hI : Integrable (A.indicator (fun y : ℝ × ℝ => f y.1)) (N.prod P) := by
    apply Integrable.indicator _ hA
    simpa only [mul_one] using hI'
  rw [poissonCrossing,← integral_indicator hA,integral_prod _ hI,
    sizeWeighted_integral ν hs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hs,hcontact] with w hw hc
  change w*(∫ x, A.indicator (fun y : ℝ × ℝ => f y.1) (w,x) ∂P) = L*(w^2*f w)
  have hE : (fun x : ℝ => A.indicator (fun y : ℝ × ℝ => f y.1) (w,x)) =
      (Ioc (b-w) b).indicator (fun _ => f w) := by
    funext x
    by_cases hx : x ∈ Ioc (b-w) b <;>
      simp [hx,show ((w,x) ∈ A ↔ x ∈ Ioc (b-w) b) from Iff.rfl]
  rw [hE,integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,
    ← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.mpr (sub_le_self b hw)) measurableSet_Iic]
  change w*((P.real (Iic b)-shiftedCutoff P b w)*f w) = _
  rw [hc]
  ring

theorem poissonCrossing_exp_integrable {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (b s : ℝ) :
    Integrable (fun y => Real.exp (s*(y.2-b+y.1))) (poissonCrossing P ν b) := by
  let := poissonCrossing_finite (P := P) hν (hs.mono fun _ h => h.1.le) b
  apply (integrable_const (Real.exp |s|)).mono_nonneg (by fun_prop)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)
  filter_upwards [poissonCrossing_overshoot_bounds (P := P) hs b] with y hy
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self s) hy.1.le).trans
    (by simpa using mul_le_mul_of_nonneg_left (hy.2.1.trans hy.2.2) (abs_nonneg s))

theorem poissonCrossing_derivative_comparisons {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) {b L : ℝ}
    (hL : 0 < L) (hcontact : ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w) (s : ℝ) :
    let A := (1-Real.exp (-s))*(∫ y, Real.exp (s*(y.2-b+y.1)) ∂poissonCrossing P ν b)/L
    let B := ∫ w, w*(Real.exp (s*w)-1) ∂ν
    let C := (∫ w, w^2 ∂ν)*(Real.exp s-1)
    A ≤ B ∧ A ≤ C ∧ ((¬ ∀ᵐ w ∂ν, w = 1) → s ≠ 0 → A < B) := by
  intro A B C
  let U (y : ℝ × ℝ) := y.2-b+y.1
  let f (u : ℝ) := (1-Real.exp (-s))*Real.exp (s*u)
  let N := sizeWeighted ν
  let M := poissonCrossing P ν b
  have hn := hs.mono fun _ h => h.1.le
  let := sizeWeighted_finite hn hν
  let := poissonCrossing_finite (P := P) hν hn b
  have hN : Integrable (fun w => Real.exp (s*w)) N := by
    apply (integrable_const (Real.exp |s|)).mono_nonneg (by fun_prop)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
    have hw := (withDensity_absolutelyContinuous ν (fun w => ENNReal.ofReal w)).ae_le hs
    filter_upwards [hw] with w hw
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self s) hw.1.le).trans
      (by simpa using mul_le_mul_of_nonneg_left hw.2 (abs_nonneg s)))
  have hf : Integrable f N := hN.const_mul _
  have hU : Integrable (fun y => f (U y)) M := (poissonCrossing_exp_integrable hν hs b s).const_mul _
  have hfst : Integrable (fun y : ℝ × ℝ => f y.1) M := by
    apply Integrable.mono_measure _ Measure.restrict_le_self
    simpa only [mul_one] using hf.mul_prod (integrable_const (μ := P) (1 : ℝ))
  have hmid : (∫ y, f (U y) ∂M) ≤ ∫ y, f y.1 ∂M := integral_mono_ae hU hfst
    ((poissonCrossing_overshoot_bounds (P := P) hs b).mono fun _ h => tilt_signed_exp_mono h.2.1)
  have hA : A = (∫ y, f (U y) ∂M)/L := by simp [A, f, U, M, integral_const_mul]
  have hmid' : A ≤ ∫ w, w^2*f w ∂ν := by
    rw [hA,div_le_iff₀ hL]
    exact hmid.trans_eq ((poissonCrossing_integral_fst_of_contact hν hn hcontact f hf).trans (mul_comm _ _))
  have hI (g : ℝ → ℝ) (hg : AEStronglyMeasurable g ν) (D : ℝ)
      (hb : ∀ᵐ w ∂ν, ‖g w‖ ≤ D*w) : Integrable g ν :=
    (hν.const_mul D).mono' hg hb
  have hf' : Integrable (fun w => w^2*f w) ν := by
    apply hI _ (by unfold f; fun_prop) (|1-Real.exp (-s)| * Real.exp |s|)
    filter_upwards [hs] with w hw
    have he : Real.exp (s*w) ≤ Real.exp |s| := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_abs_self s) hw.1.le).trans
        (by simpa using mul_le_mul_of_nonneg_left hw.2 (abs_nonneg s)))
    have hw2 : w^2 ≤ w := by nlinarith only [mul_le_mul_of_nonneg_left hw.2 hw.1.le]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hw.1.le]
    dsimp [f]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ w*(|1-Real.exp (-s)| * Real.exp |s|) :=
        mul_le_mul hw2 (mul_le_mul_of_nonneg_left he (abs_nonneg _))
          (by positivity) hw.1.le
      _ = _ := mul_comm _ _
  have hB' : Integrable (fun w => w*(Real.exp (s*w)-1)) ν := by
    apply hI _ (by fun_prop) (Real.exp |s|+1)
    filter_upwards [hs] with w hw
    have he : Real.exp (s*w) ≤ Real.exp |s| := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_abs_self s) hw.1.le).trans
        (by simpa using mul_le_mul_of_nonneg_left hw.2 (abs_nonneg s)))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw.1.le]
    calc
      _ ≤ w*(Real.exp (s*w)+1) := mul_le_mul_of_nonneg_left
        (by simpa [abs_of_pos (Real.exp_pos _)] using abs_sub (Real.exp (s*w)) 1) hw.1.le
      _ ≤ _ := by rw [mul_comm (Real.exp |s|+1) w]; exact mul_le_mul_of_nonneg_left (add_le_add_left he 1) hw.1.le
  have hle : ∀ᵐ w ∂ν, w^2*f w ≤ w*(Real.exp (s*w)-1) := by
    filter_upwards [hs] with w hw
    have h := tilted_secant_bound (s := s) (N := (0 : ℝ)) hw.1 (by simpa using hw.2) (le_refl w)
    simp only [sub_zero, mul_zero, Real.exp_zero] at h
    have h' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hw.1).mp h) hw.1.le
    dsimp [f]
    nlinarith only [h']
  have hC : A ≤ C := by
    have he : f 1 = Real.exp s-1 := by
      rw [show f 1 = (1-Real.exp (-s))*Real.exp s by simp [f], sub_mul, one_mul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h := integral_mono_ae hU (integrable_const (f 1))
      ((poissonCrossing_overshoot_bounds (P := P) hs b).mono fun _ hw =>
        tilt_signed_exp_mono (hw.2.1.trans hw.2.2))
    rw [integral_const, smul_eq_mul, poissonCrossing_mass_of_contact hν hn hcontact, he] at h
    rw [hA, div_le_iff₀ hL]
    exact h.trans_eq (by dsimp [C]; ring)
  refine ⟨hmid'.trans (integral_mono_ae hf' hB' hle), hC, fun hnon hs₀ => hmid'.trans_lt ?_⟩
  have hstrict : ∀ᵐ w ∂ν, w < 1 → w^2*f w < w*(Real.exp (s*w)-1) := by
    filter_upwards [hs] with w hw hw₁
    have h := tilted_secant_bound_strict (s := s) hs₀ (N := (0 : ℝ)) hw.1
      (by simpa using hw₁) (le_refl w)
    simp only [sub_zero, mul_zero, Real.exp_zero] at h
    have h' := mul_lt_mul_of_pos_left ((lt_div_iff₀ hw.1).mp h) hw.1
    dsimp [f]
    nlinarith only [h']
  have hpos : 0 < ∫ w, w*(Real.exp (s*w)-1)-w^2*f w ∂ν := by
    apply (integral_pos_iff_support_of_nonneg_ae (hle.mono fun _ h => sub_nonneg.mpr h)
      (hB'.sub hf')).mpr
    by_contra! hzero
    have he : ∀ᵐ w ∂ν, w*(Real.exp (s*w)-1)-w^2*f w = 0 := by
      rw [ae_iff]
      exact le_antisymm hzero bot_le
    apply hnon
    filter_upwards [hs,hstrict,he] with w hw ht he'
    exact hw.2.eq_of_not_lt (fun h => (sub_pos.mpr (ht h)).ne' he')
  rw [integral_sub hB' hf'] at hpos
  exact sub_pos.mp hpos

end Chord
