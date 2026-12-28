module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SumIntegralComparisons

@[expose] public section

/-! Gaussian lattice-tail normalization for the sparse split (§3.1). -/

open Set MeasureTheory Function

noncomputable section

namespace Diffuse

def splitGaussianKernel (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / ((2 : ℕ) : ℝ)))

private theorem splitGaussianKernel_integrable : Integrable splitGaussianKernel := by
  convert (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)) using 1
  ext x
  unfold splitGaussianKernel
  congr 1
  ring

private theorem splitGaussianKernel_antitone : AntitoneOn splitGaussianKernel (Ici 0) := by
  intro x hx y hy hxy
  apply Real.exp_le_exp.mpr
  have hx₀ : 0 ≤ x := hx
  have hy₀ : 0 ≤ y := hy
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx₀ hy₀)]

private theorem gaussianTail_lower (a : ℝ) (ha : 0 ≤ a) :
    splitGaussianKernel a ≤ Real.exp (3 / 2) * (1 + a) * ∫ x in Ioi a, splitGaussianKernel x := by
  let w := 1 / (1 + a)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw₁ : w ≤ 1 := (div_le_one (by linarith : 0 < (1 + a))).mpr (by linarith)
  have haw : a * w ≤ 1 := by dsimp [w]; rw [mul_one_div]; exact (div_le_one (by linarith)).mpr (by linarith)
  have hb : ∀ x ∈ Ioc a (a + w), Real.exp (-(3 / 2)) * splitGaussianKernel a ≤ splitGaussianKernel x := by
    intro x hx
    have hax : 0 ≤ x - a := sub_nonneg.mpr hx.1.le
    have hxw : x - a ≤ w := by linarith [hx.2]
    have h₁ : a * (x - a) ≤ 1 := (mul_le_mul_of_nonneg_left hxw ha).trans haw
    have h₂ : (x - a)^2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hxw.trans hw₁)) (by linarith : 0 ≤ 1 + (x - a))]
    rw [splitGaussianKernel, splitGaussianKernel, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hi (s : Set ℝ) : IntegrableOn splitGaussianKernel s := splitGaussianKernel_integrable.integrableOn
  have hmono : (∫ x in Ioc a (a + w), Real.exp (-(3 / 2)) * splitGaussianKernel a) ≤
      ∫ x in Ioi a, splitGaussianKernel x := by
    refine (setIntegral_mono_on (integrableOn_const (measure_Ioc_lt_top.ne))
      (hi _) measurableSet_Ioc hb).trans ?_
    exact setIntegral_mono_set (hi _) (ae_of_all _ (fun x => Real.exp_nonneg _)) (ae_of_all _ fun _ hx => Ioc_subset_Ioi_self hx)
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    add_sub_cancel_left, ENNReal.toReal_ofReal hw.le] at hmono
  have hcoef : 0 < Real.exp (3 / 2) * (1 + a) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hmono hcoef.le
  have heq : (Real.exp (3 / 2) * (1 + a)) *
      (w * (Real.exp (-(3 / 2)) * splitGaussianKernel a)) = splitGaussianKernel a := by
    dsimp [w]
    rw [Real.exp_neg]
    field_simp
  rwa [heq] at hprod

/-- A Gaussian lattice tail of mesh `δ` differs from the integral by at
most the first rectangle, and hence by order `δ (1+a)` relative error. -/
theorem splitGaussian_lattice_tail (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) :
    let I := ∫ x in Ioi a, splitGaussianKernel x
    let S := δ * ∑' j : ℕ, splitGaussianKernel (a + δ * j)
    I ≤ S ∧ S ≤ (1 + Real.exp (3 / 2) * δ * (1 + a)) * I := by
  intro I S
  let φ (x : ℝ) := a + δ * x
  let f (x : ℝ) := splitGaussianKernel (φ x)
  have hφ : Injective φ := by
    intro x y h
    dsimp [φ] at h
    exact mul_left_cancel₀ hδ.ne' (add_left_cancel h)
  have him : φ '' Ioi 0 = Ioi a := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change a < a + δ * y
      linarith [mul_pos hδ hy]
    · intro hx
      refine ⟨(x - a) / δ, div_pos (sub_pos.mpr hx) hδ, ?_⟩
      dsimp [φ]
      field_simp
      ring
  have hderiv (x : ℝ) : HasDerivAt φ δ x :=
    by simpa [φ, id] using ((hasDerivAt_id x).const_mul δ).const_add a
  have hInt := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := φ) measurableSet_Ioi (fun x _ => (hderiv x).hasDerivWithinAt) hφ.injOn
    splitGaussianKernel
  rw [him] at hInt
  have hsc : IntegrableOn (fun x => δ • f x) (Ioi 0) := by
    simpa only [abs_of_pos hδ] using hInt.mp splitGaussianKernel_integrable.integrableOn
  have hf : IntegrableOn f (Ioi 0) := by
    have h := hsc.const_mul δ⁻¹
    simpa only [IntegrableOn, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] using h
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    have hx₀ : 0 ≤ x := hx
    have hy₀ : 0 ≤ y := hy
    exact splitGaussianKernel_antitone (by dsimp [φ]; positivity : 0 ≤ φ x)
      (by dsimp [φ]; positivity : 0 ≤ φ y) (by dsimp [φ]; gcongr)
  have hnonneg : ∀ x ∈ Ioi 0, 0 ≤ f x := fun _ _ => Real.exp_nonneg _
  have heq := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) (f := φ)
    measurableSet_Ioi (fun x _ => (hderiv x).hasDerivWithinAt) hφ.injOn splitGaussianKernel
  rw [him] at heq
  have heq' : I = δ * ∫ x in Ioi (0 : ℝ), f x := by
    rw [← integral_const_mul]
    simpa only [abs_of_pos hδ, smul_eq_mul] using heq
  have h₁ : I ≤ S := by
    rw [heq']
    exact mul_le_mul_of_nonneg_left
      (hanti.integral_le_tsum (hanti.summable_of_integrableOn_Ioi_zero hf hnonneg) hnonneg) hδ.le
  refine ⟨h₁, ?_⟩
  have h₂ : S ≤ I + δ * splitGaussianKernel a := by
    rw [heq']
    have h := mul_le_mul_of_nonneg_left (hanti.tsum_le_integral hf hnonneg) hδ.le
    simpa [S, f, φ, mul_add, add_comm] using h
  have h₃ := mul_le_mul_of_nonneg_left (gaussianTail_lower a ha) hδ.le
  exact h₂.trans (by nlinarith)

end Diffuse
