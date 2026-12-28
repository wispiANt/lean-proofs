module

public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.Recover.LogWidthTransfer

@[expose] public section

open MeasureTheory
open scoped symmDiff

namespace Window.Recover

noncomputable def sectionMass {A B : Type*} [MeasurableSpace B]
    (ν : Measure B) (E : Set (A × B)) (x : A) : ℝ :=
  ν.real (Prod.mk x ⁻¹' E)

theorem prod_real_sections {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Set (A × B)} (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ x, sectionMass ν E x ∂μ := by
  rw [Measure.real,Measure.prod_apply hE]
  exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (Filter.Eventually.of_forall fun x => measure_lt_top _ _)).symm

theorem sectionMass_integrable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (A × B)} (hE : MeasurableSet E) :
    Integrable (sectionMass ν E) μ := by
  apply Integrable.of_bound (C := 1)
  · exact (measurable_measure_prodMk_left hE).ennreal_toReal.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      unfold sectionMass
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one

/-- In product coordinates, the growth of the enlarged carrier is the
integral of the sectionwise growth. -/
theorem gaussian_section_growth {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {E E' : Set (A × B)} (hE : MeasurableSet E) (hE' : MeasurableSet E')
    {d : ℝ}
    (hGrowth : ∀ x, d*(sectionMass ν E x*(1-sectionMass ν E x)) ≤
      sectionMass ν E' x-sectionMass ν E x) :
    d*(∫ x, sectionMass ν E x*(1-sectionMass ν E x) ∂μ) ≤
      (μ.prod ν).real E'-(μ.prod ν).real E := by
  have hB := sectionMass_integrable μ ν hE
  have hd : Integrable (fun x => d*(sectionMass ν E x*(1-sectionMass ν E x))) μ := by
    apply Integrable.of_bound (C := |d|)
    · exact (aestronglyMeasurable_const.mul (hB.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.sub hB.aestronglyMeasurable)))
    · refine Filter.Eventually.of_forall fun x => ?_
      have hb₀ : 0 ≤ sectionMass ν E x := measureReal_nonneg
      have hb₁ : sectionMass ν E x ≤ 1 := measureReal_le_one
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hb₀ (sub_nonneg.mpr hb₁))]
      apply mul_le_of_le_one_right (abs_nonneg _)
      exact mul_le_one₀ hb₁ (sub_nonneg.mpr hb₁) (by linarith)
  have h := integral_mono hd ((sectionMass_integrable μ ν hE').sub hB) hGrowth
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub (sectionMass_integrable μ ν hE') hB,
    ← prod_real_sections μ ν hE',← prod_real_sections μ ν hE] at h
  exact h

/-- The monotone transverse sections can be rounded pointwise at mass
one half. The result is nested with any longitudinal halfspace. -/
theorem gaussian_section_rounding {B : Type*} [MeasurableSpace B]
    (μ : Measure ℝ) (ν : Measure B) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (ℝ × B)} (hE : MeasurableSet E)
    (hMono : Antitone (sectionMass ν E)) (z : ℝ) :
    let T : Set (ℝ × B) := {x | x.1 ≤ z}
    (μ.prod ν).real (E ∆ T) ≤
      4*(∫ x, sectionMass ν E x*(1-sectionMass ν E x) ∂μ) +
        |(μ.prod ν).real E-(μ.prod ν).real T| := by
  dsimp only
  let A := μ.prod ν
  let b := sectionMass ν E
  let H : Set (ℝ × B) := {x | 1/2 ≤ b x.1}
  let T : Set (ℝ × B) := {x | x.1 ≤ z}
  have hB : Measurable b := (measurable_measure_prodMk_left hE).ennreal_toReal
  have hH : MeasurableSet H := measurableSet_le measurable_const (hB.comp measurable_fst)
  have hT : MeasurableSet T := measurableSet_le measurable_fst measurable_const
  have hNested : H ⊆ T ∨ T ⊆ H := by
    by_cases h : H ⊆ T
    · exact Or.inl h
    · refine Or.inr fun x hx => ?_
      obtain ⟨y,hy,hyT⟩ := Set.not_subset.mp h
      have hxy : x.1 ≤ y.1 := (show x.1 ≤ z from hx).trans (lt_of_not_ge hyT).le
      exact (show (1/2 : ℝ) ≤ b y.1 from hy).trans (hMono hxy)
  have hFirst : A.real (E ∆ H) ≤
      2*(∫ x, b x*(1-b x) ∂μ) := by
    change (μ.prod ν).real (E ∆ H) ≤ _
    rw [prod_real_sections μ ν (hE.symmDiff hH)]
    rw [← integral_const_mul]
    apply integral_mono (sectionMass_integrable μ ν (hE.symmDiff hH))
    · apply Integrable.of_bound (C := 2)
      · exact (measurable_const.mul (hB.mul (measurable_const.sub hB))).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x => ?_
        have hb₀ : 0 ≤ b x := measureReal_nonneg
        have hb₁ : b x ≤ 1 := measureReal_le_one
        rw [Real.norm_eq_abs,abs_of_nonneg (by exact mul_nonneg (by norm_num) (mul_nonneg hb₀ (sub_nonneg.mpr hb₁)))]
        nlinarith only [mul_nonneg hb₀ hb₀,hb₁]
    · intro x
      have hb₀ : 0 ≤ b x := measureReal_nonneg
      have hb₁ : b x ≤ 1 := measureReal_le_one
      by_cases hx : 1/2 ≤ b x
      · have he : Prod.mk x ⁻¹' (E ∆ H) = (Prod.mk x ⁻¹' E)ᶜ := by
          ext y
          have hx' : (2 : ℝ)⁻¹ ≤ b x := by simpa only [one_div] using hx
          simp [H,hx',not_lt.mpr hx',symmDiff_def]
        change ν.real (Prod.mk x ⁻¹' (E ∆ H)) ≤ _
        have hOne : ν.real Set.univ = 1 := by simp [Measure.real]
        rw [he,measureReal_compl (measurable_prodMk_left hE),hOne]
        change 1-b x ≤ _
        nlinarith only [mul_nonneg (sub_nonneg.mpr hb₁) (show 0 ≤ 2*b x-1 by linarith only [hx])]
      · have he : Prod.mk x ⁻¹' (E ∆ H) = Prod.mk x ⁻¹' E := by
          ext y
          have hx' : b x < (2 : ℝ)⁻¹ := by simpa only [one_div] using lt_of_not_ge hx
          simp [H,hx',not_le.mpr hx',symmDiff_def]
        change ν.real (Prod.mk x ⁻¹' (E ∆ H)) ≤ _
        rw [he]
        change b x ≤ _
        nlinarith only [mul_nonneg hb₀ (show 0 ≤ 1-2*b x by linarith only [lt_of_not_ge hx])]
  have hComp : A.real (H ∆ T) = |A.real H-A.real T| := by
    rcases hNested with h | h
    · have hHT := measureReal_mono (μ := A) h
      rw [measureReal_symmDiff_eq hH hT,Set.sdiff_eq_empty.mpr h,measureReal_empty,zero_add,
        measureReal_sdiff h hH,abs_of_nonpos (sub_nonpos.mpr hHT),neg_sub]
    · have hTH := measureReal_mono (μ := A) h
      rw [measureReal_symmDiff_eq hH hT,Set.sdiff_eq_empty.mpr h,measureReal_empty,add_zero,
        measureReal_sdiff h hT,abs_of_nonneg (sub_nonneg.mpr hTH)]
  have h := measureReal_symmDiff_le (μ := A) (s := E) (t := H) T
  have hMass := abs_measureReal_sub_le_measureReal_symmDiff (μ := A) hH.nullMeasurableSet hE.nullMeasurableSet
  rw [symmDiff_comm H E] at hMass
  have hGap := abs_add_le (A.real H-A.real E) (A.real E-A.real T)
  rw [show A.real H-A.real E+(A.real E-A.real T)=A.real H-A.real T by ring] at hGap
  change A.real (E ∆ T) ≤ _
  linarith only [h,hComp,hMass,hGap,hFirst]

end Window.Recover
