module

public import Scalar

@[expose] public section

open MeasureTheory Set intervalIntegral
noncomputable section
namespace TwoColours.Clock
variable {E : ℝ → ℝ → ℝ} {p l : ℝ}

/-- The negative right derivative of the cost on the forced interval.
One-sided derivatives allow both clock knots and price cutoffs. -/
structure Density (E : ℝ → ℝ → ℝ) (l p : ℝ) (f : ℝ → ℝ) : Prop where
  int : IntegrableOn f (Icc l p)
  nn : ∀ v ∈ Ioo l p, 0 ≤ f v
  deriv : ∀ v ∈ Ioo l p, HasDerivWithinAt (fun b => -E b p) (f v) (Ioi v) v

variable {f : ℝ → ℝ}

lemma Density.ae_nn (hf : Density E l p f) :
    0 ≤ᵐ[volume.restrict (Icc l p)] f := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono hf.nn

theorem Regular.with_density (he : Regular E) (hp : p ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ l)
    (hf : Density E l p f) :
    he.measure hp l = (volume.restrict (Icc l p)).withDensity (fun v => ENNReal.ofReal (f v)) := by
  apply Measure.ext_of_Icc
  intro a b _
  rw [Regular.measure,Measure.restrict_apply measurableSet_Icc,
    withDensity_apply _ measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    Icc_inter_Icc]
  let x := max a l
  let y := min b p
  change (he.cumulative hp).measure (Icc x y) =
    ∫⁻ v in Icc x y, ENNReal.ofReal (f v)
  by_cases h : x ≤ y
  · have hx : l ≤ x := le_max_right _ _
    have hy : y ≤ p := min_le_right _ _
    have sub := Icc_subset_Icc hx hy
    have hs := Icc_subset_Icc (hl.trans hx) hy
    have hi := hf.int.mono_set sub
    have hn : 0 ≤ᵐ[volume.restrict (Icc x y)] f :=
      ae_mono (Measure.restrict_mono sub le_rfl) hf.ae_nn
    have eq := integral_eq_sub_of_hasDeriv_right_of_le h
      ((he _ hp).1.neg.mono hs)
      (fun v hv => hf.deriv v ⟨hx.trans_lt hv.1,hv.2.trans_le hy⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hi)
    have hc : Continuous (he.cumulative hp) :=
      (he _ hp).1.neg.comp_continuous (by fun_prop) (fun v =>
        ⟨le_max_left _ _,max_le hp.1.le (min_le_right _ _)⟩)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_Icc_eq_integral_Ioc,
      ← integral_of_le h,eq,StieltjesFunction.measure_Icc,
      (show Monotone (he.cumulative hp) from (he.cumulative hp).mono').continuousWithinAt_Iio_iff_leftLim_eq.mp hc.continuousWithinAt]
    simp [Regular.cumulative_apply,min_eq_left hy,min_eq_left (h.trans hy),
      hl.trans hx,(hl.trans hx).trans h]
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge h)]

theorem early_density {r : ℕ} (C : Clock r) (a : ℕ) (he : Regular E)
    (hp : p ∈ Ioo (0:ℝ) 1) (hl : 0 ≤ l) (hf : Density E l p f) :
    C.earlyRate a l p (he.measure hp l) =
      (∫ v in Icc l p, 2^r * C.h v^(r-1-a) * f v) / (C.β l-C.β p) := by
  rw [earlyRate,he.with_density hp hl hf,integral_withDensity_eq_integral_toReal_smul₀
    hf.int.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hf.ae_nn] with v hv
  rw [ENNReal.toReal_ofReal hv,smul_eq_mul]
  ring

end TwoColours.Clock
