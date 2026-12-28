module

public import ShareIntegral

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace TwoColours.Clock.Regular
variable {E : ℝ → ℝ → ℝ} (h : Regular E) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
include h hp

lemma nonneg {b : ℝ} (hb : b ∈ Icc 0 p) : 0 ≤ E b p := by
  obtain ⟨_,ha,hz⟩ := h _ hp
  exact hz ▸ ha hb ⟨hp.1.le,le_rfl⟩ hb.2

omit h in
lemma clamp_mem (x : ℝ) : max 0 (min x p) ∈ Icc 0 p :=
  ⟨le_max_left _ _,max_le hp.1.le (min_le_right _ _)⟩

def cumulative : StieltjesFunction ℝ where
  toFun x := -E (max 0 (min x p)) p
  mono' := fun x y hxy => neg_le_neg ((h _ hp).2.1 (clamp_mem hp _) (clamp_mem hp _)
    (max_le_max le_rfl (min_le_min hxy le_rfl)))
  right_continuous' := fun x =>
    ((h _ hp).1.neg.comp_continuous (by fun_prop) (clamp_mem hp)).continuousWithinAt

lemma cumulative_apply (x : ℝ) : h.cumulative hp x = -E (max 0 (min x p)) p := rfl

def measure (l : ℝ) := (h.cumulative hp).measure.restrict (Icc l p)

instance finite (l : ℝ) : IsFiniteMeasure (h.measure hp l) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

theorem tail {l b : ℝ} (hl : 0 ≤ l) (hb : b ∈ Icc l p) :
    (h.measure hp l).real (Icc b p) = E b p := by
  have hc : Continuous (h.cumulative hp) :=
    (h _ hp).1.neg.comp_continuous (by fun_prop) (clamp_mem hp)
  have h0 := hl.trans hb.1
  rw [measureReal_def,measure,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc hb.1 le_rfl),StieltjesFunction.measure_Icc,
    (show Monotone (h.cumulative hp) from (h.cumulative hp).mono').continuousWithinAt_Iio_iff_leftLim_eq.mp hc.continuousWithinAt]
  simp [cumulative_apply,min_eq_left hb.2,h0,hp.1.le,(h _ hp).2.2,
    ENNReal.toReal_ofReal (h.nonneg hp ⟨h0,hb.2⟩)]

end TwoColours.Clock.Regular
