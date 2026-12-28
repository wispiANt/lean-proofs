module

public import Root
public import Mathlib.MeasureTheory.Measure.Stieltjes

@[expose] public section

/-! The independent clock law with the possible atom at zero. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace TwoColours.Clock
variable {r : ℕ} (C : Clock r)

def clip (x : ℝ) := max 0 (min x 1)
private lemma clipped (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

private lemma hc' : Continuous (C.h ∘ clip) :=
  C.hc.comp_continuous (by unfold clip; fun_prop) clipped

def distribution : StieltjesFunction ℝ where
  toFun x := if 0 ≤ x then C.h (clip x) else 0
  mono' := by
    intro a b hab
    dsimp only
    by_cases ha : 0 ≤ a
    · rw [ite_eq_left ha,ite_eq_left (ha.trans hab)]
      exact C.hm (clipped a) (clipped b) (max_le_max le_rfl (min_le_min hab le_rfl))
    rw [ite_eq_right ha]
    split
    · exact (C.hpos (clipped b)).le
    · exact le_rfl
  right_continuous' := by
    intro x
    by_cases hx : 0 ≤ x
    · exact (C.hc'.continuousAt.continuousWithinAt).congr
        (fun _ hy => ite_eq_left (hx.trans hy)) (ite_eq_left hx)
    · apply ContinuousAt.continuousWithinAt
      unfold ContinuousAt
      dsimp only
      rw [ite_eq_right hx]
      exact tendsto_const_nhds.congr' ((eventually_lt_nhds (not_le.mp hx)).mono
        fun y hy => (ite_eq_right (not_le.mpr hy)).symm)

lemma dist_bot : Tendsto C.distribution atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun x hx =>
    (show C.distribution x = 0 from ite_eq_right (not_le.mpr hx)).symm)

lemma dist_top : Tendsto C.distribution atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  change 1 = (if 0 ≤ x then C.h (clip x) else 0)
  simp [clip,zero_le_one.trans hx,min_eq_right hx,C.h1]

instance probability : IsProbabilityMeasure C.distribution.measure :=
  C.distribution.isProbabilityMeasure C.dist_bot C.dist_top

lemma dist_eq {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : C.distribution v = C.h v := by
  change (if 0 ≤ v then C.h (clip v) else 0) = C.h v
  simp [clip,hv.1,min_eq_left hv.2]

lemma cdf {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (C.distribution.measure (Iic v)).toReal = C.h v := by
  rw [C.distribution.measure_Iic C.dist_bot, C.dist_eq hv, sub_zero,
    ENNReal.toReal_ofReal (C.hpos hv).le]

lemma survival {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    (C.distribution.measure (Ici v)).toReal = 1-C.h v := by
  have h : ContinuousAt C.distribution v := by
    apply C.hc'.continuousAt.congr
    filter_upwards [eventually_gt_nhds hv.1] with x hx
    exact (show C.distribution x = C.h (clip x) from ite_eq_left hx.le).symm
  have hv' := Ioo_subset_Icc_self hv
  have hh : C.h v ≤ 1 := (C.hm hv' (by simp) hv'.2).trans_eq C.h1
  rw [C.distribution.measure_Ici C.dist_top,
    (show Monotone C.distribution from C.distribution.mono').continuousWithinAt_Iio_iff_leftLim_eq.mp h.continuousWithinAt,
    C.dist_eq hv', ENNReal.toReal_ofReal (sub_nonneg.mpr hh)]

end TwoColours.Clock
