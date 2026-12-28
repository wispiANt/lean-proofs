module

public import UnequalScalar

@[expose] public section

/- Adapted from Density.lean. The cost is already
   an integral, so no further differentiability at knots is needed. -/
open MeasureTheory Set TwoColours
noncomputable section
namespace AllColours

def tailCost (f : ℝ → ℝ → ℝ) (l p : ℝ) := ∫ v in l..p, f p v

structure Valid (f : ℝ → ℝ → ℝ) : Prop where
  int : ∀ p ∈ Ioo (0:ℝ) 1, IntegrableOn (f p) (Icc 0 p)
  nn : ∀ p ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo 0 p, 0 ≤ f p v

namespace Valid
variable {f : ℝ → ℝ → ℝ} (h : Valid f) {p l x y : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
include h hp

lemma ae_nn (hx : 0 ≤ x) (hy : y ≤ p) :
    0 ≤ᵐ[volume.restrict (Icc x y)] f p := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun v hv =>
    h.nn p hp v ⟨hx.trans_lt hv.1,hv.2.trans_le hy⟩

lemma diff (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ p) :
    (∫ v in x..y, f p v) = tailCost f x p - tailCost f y p := by
  have sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ p) :
      IntervalIntegrable (f p) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((h.int p hp).mono_set (Icc_subset_Icc ha hb))
  exact eq_sub_iff_add_eq.mpr (intervalIntegral.integral_add_adjacent_intervals
    (sub hx hxy hy) (sub (hx.trans hxy) hy le_rfl))

omit hp in
lemma regular : Clock.Regular (tailCost f) := by
  intro p hp
  refine ⟨?_,?_,by simp [tailCost]⟩
  · have hi := h.int p hp
    rw [← uIcc_of_le hp.1.le] at hi ⊢
    exact intervalIntegral.continuousOn_primitive_interval_left hi
  · intro x hx y hy hxy
    apply sub_nonneg.mp
    rw [← h.diff hp hx.1 hxy hy.2,intervalIntegral.integral_of_le hxy,
      ← integral_Icc_eq_integral_Ioc]
    exact integral_nonneg_of_ae (h.ae_nn hp hx.1 hy.2)

theorem measure_eq (hl : 0 ≤ l) :
    h.regular.measure hp l =
      (volume.restrict (Icc l p)).withDensity (fun v => ENNReal.ofReal (f p v)) := by
  have he := h.regular
  apply Measure.ext_of_Icc
  intro a b _
  rw [Clock.Regular.measure,Measure.restrict_apply measurableSet_Icc,
    withDensity_apply _ measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    Icc_inter_Icc]
  let x := max a l
  let y := min b p
  change (he.cumulative hp).measure (Icc x y) =
    ∫⁻ v in Icc x y, ENNReal.ofReal (f p v)
  by_cases hxy : x ≤ y
  · have hx : l ≤ x := le_max_right _ _
    have hy : y ≤ p := min_le_right _ _
    have hs := Icc_subset_Icc (hl.trans hx) hy
    have hi := (h.int p hp).mono_set hs
    have hn := h.ae_nn hp (hl.trans hx) hy
    have eq := h.diff hp (hl.trans hx) hxy hy
    have hc : Continuous (he.cumulative hp) :=
      (he _ hp).1.neg.comp_continuous (by fun_prop) (fun v =>
        ⟨le_max_left _ _,max_le hp.1.le (min_le_right _ _)⟩)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hxy,eq,StieltjesFunction.measure_Icc,
      (show Monotone (⇑(he.cumulative hp)) from (he.cumulative hp).mono').continuousWithinAt_Iio_iff_leftLim_eq.mp hc.continuousWithinAt]
    simp [Clock.Regular.cumulative_apply,min_eq_left hy,min_eq_left (hxy.trans hy),
      hl.trans hx,(hl.trans hx).trans hxy,sub_eq_add_neg,add_comm]
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hxy)]

theorem corrected_density {r : ℕ} (C : Clock r) (a : ℕ) (hl : 0 ≤ l) :
    C.correctedRate a l p (h.regular.measure hp l) =
      (∫ v in Icc l p, 2^r * C.h v^(r-1-a) * f p v) / (C.corrected l-C.corrected p) := by
  have hi := (h.int p hp).mono_set (Icc_subset_Icc hl le_rfl)
  rw [Clock.correctedRate,h.measure_eq hp hl,integral_withDensity_eq_integral_toReal_smul₀
    hi.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [h.ae_nn hp hl le_rfl] with v hv
  rw [ENNReal.toReal_ofReal hv,smul_eq_mul]
  ring

end Valid
end AllColours
