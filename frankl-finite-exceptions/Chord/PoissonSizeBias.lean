module

public import Chord.PoissonExponentDerivative
public import Chord.PoissonCutoffShift

@[expose] public section

/-! Size biasing a Poisson sum is convolution with the intensity
weighted by the jump size. This proves the cutoff version of the
Poisson shift identity without a point-process representation. -/

open MeasureTheory Set
open scoped MeasureTheory ENNReal

namespace Chord

theorem ext_of_laplace_eq_finite {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x)
    (h : ∀ k : ℕ, laplace P k = laplace Q k) : P = Q := by
  have he : P univ = Q univ := by
    have hh := h 0
    have hr : P.real univ = Q.real univ := by simpa [laplace] using hh
    exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top Q _) |>.mp hr
  by_cases h₀ : P = 0
  · rw [h₀]
    exact (Measure.measure_univ_eq_zero.mp (he.symm.trans (by simp [h₀]))).symm
  have hQ₀ : Q ≠ 0 := by
    intro h'
    apply h₀
    exact Measure.measure_univ_eq_zero.mp (he.trans (by simp [h']))
  let := normalizedMarks_isProbability P h₀
  let := normalizedMarks_isProbability Q hQ₀
  have hPQ : normalizedMarks P = normalizedMarks Q := by
    apply ext_of_laplace_eq (normalizedMarks_support P (s := Ici 0) hP)
      (normalizedMarks_support Q (s := Ici 0) hQ)
    intro k
    have hh := congrArg ENNReal.toReal he
    change P.real univ = Q.real univ at hh
    unfold laplace
    rw [normalizedMarks_integral,normalizedMarks_integral,hh,show (∫ y, Real.exp (-(k : ℝ)*y) ∂P) = _ from h k]
    rfl
  have hP₀ : P univ ≠ 0 := fun h => h₀ (Measure.measure_univ_eq_zero.mp h)
  have hr := congrArg (fun R : Measure ℝ => P univ • R) hPQ
  rw [normalizedMarks,normalizedMarks,← he,smul_smul,smul_smul,
    ENNReal.mul_inv_cancel hP₀ (measure_ne_top _ _),one_smul,one_smul] at hr
  exact hr

noncomputable def sizeWeighted (P : Measure ℝ) : Measure ℝ :=
  P.withDensity (fun x => ENNReal.ofReal x)

theorem sizeWeighted_integral (P : Measure ℝ) (hP : ∀ᵐ x ∂P, 0 ≤ x) (f : ℝ → ℝ) :
    (∫ x, f x ∂sizeWeighted P) = ∫ x, x*f x ∂P := by
  rw [sizeWeighted,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hP] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem sizeWeighted_finite {P : Measure ℝ} (hP : ∀ᵐ x ∂P, 0 ≤ x)
    (hI : Integrable (fun x : ℝ => x) P) : IsFiniteMeasure (sizeWeighted P) := by
  constructor
  rw [sizeWeighted,withDensity_apply (fun x : ℝ => ENNReal.ofReal x) MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI hP]
  exact ENNReal.ofReal_lt_top

theorem poisson_sizeWeighted_eq_conv {P ν : Measure ℝ} [IsProbabilityMeasure P] {c : ℝ}
    (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id) :
    sizeWeighted P = ENNReal.ofReal c • (P ∗ sizeWeighted ν) := by
  have hn := hP.2.1
  have hνn := hs.mono fun _ h => h.1.le
  have hI : Integrable (fun x : ℝ => x) P := by
    have hE := (poissonSum_exponential hc hν hs hP 1).1
    apply hE.mono_nonneg aestronglyMeasurable_id hn
    filter_upwards [hn] with x hx
    change x ≤ Real.exp (1*x)
    rw [one_mul]
    linarith only [Real.add_one_le_exp x]
  let := sizeWeighted_finite hn hI
  let := sizeWeighted_finite hνn hν
  have hW (R : Measure ℝ) (hR : ∀ᵐ x ∂R, 0 ≤ x) : ∀ᵐ x ∂sizeWeighted R, 0 ≤ x :=
    (withDensity_absolutelyContinuous R (fun x => ENNReal.ofReal x)).ae_le hR
  have hconv : ∀ᵐ x ∂(P ∗ sizeWeighted ν), 0 ≤ x := by
    change ∀ᵐ x ∂(P.prod (sizeWeighted ν)).map (fun z : ℝ × ℝ => z.1+z.2), 0 ≤ x
    apply (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
    have h₁ := (Measure.quasiMeasurePreserving_fst :
      QuasiMeasurePreserving Prod.fst (P.prod (sizeWeighted ν)) P).ae hn
    have h₂ := (Measure.quasiMeasurePreserving_snd :
      QuasiMeasurePreserving Prod.snd (P.prod (sizeWeighted ν)) (sizeWeighted ν)).ae (hW ν hνn)
    filter_upwards [h₁,h₂] with x hx hy
    exact add_nonneg hx hy
  let : IsFiniteMeasure (P ∗ sizeWeighted ν) := by
    unfold Measure.conv
    infer_instance
  let : IsFiniteMeasure (ENNReal.ofReal c • (P ∗ sizeWeighted ν)) :=
    Measure.smul_finite (P ∗ sizeWeighted ν) ENNReal.ofReal_ne_top
  apply ext_of_laplace_eq_finite (hW P hn) (Measure.ae_smul_measure hconv _)
  intro k
  rw [show laplace (ENNReal.ofReal c • (P ∗ sizeWeighted ν)) k =
      c*laplace (P ∗ sizeWeighted ν) k by
    unfold laplace
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul],
    laplace_conv]
  unfold laplace
  rw [sizeWeighted_integral P hn,sizeWeighted_integral ν hνn,
    poissonSum_exponential_weighted hc hν hs hP (-(k : ℝ))]
  ring

theorem poisson_cutoff_shift_integral {P ν : Measure ℝ} [IsProbabilityMeasure P] {c b : ℝ}
    (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id) :
    (∫ x in Iic b, x ∂P) = c*∫ w, w*shiftedCutoff P b w ∂ν := by
  let := sizeWeighted_finite (hs.mono fun _ h => h.1.le) hν
  have he : (sizeWeighted P).real (Iic b) = ∫ x in Iic b, x ∂P := by
    rw [← integral_indicator_one measurableSet_Iic,sizeWeighted_integral P hP.2.1,
      ← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Iic b <;> simp [hx]
  rw [← he,poisson_sizeWeighted_eq_conv hc hν hs hP,measureReal_def,smul_apply,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]
  change c*(P ∗ sizeWeighted ν).real (Iic b) = _
  rw [conv_cutoff_eq_integral_shift,sizeWeighted_integral ν (hs.mono fun _ h => h.1.le)]

end Chord
