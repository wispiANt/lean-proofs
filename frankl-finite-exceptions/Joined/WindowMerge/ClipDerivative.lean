module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Joined.WindowMerge.ClipBounds

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section

theorem integrable_clip_weight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (a b : ℝ) (w : ℝ → ℝ) (hw : IntervalIntegrable w volume a b)
    (f : Ω × ℝ → ℝ) (hf : ClipBound univ f) :
    Integrable (fun p : Ω × ℝ => f p*w p.2) (μ.prod (volume.restrict (Ioc a b))) := by
  obtain ⟨hm,C,hC,hf⟩ := hf
  have hi := hw.1.comp_snd μ
  refine Integrable.mono' (hi.norm.const_mul C) (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun p => by
    rw [norm_mul,Real.norm_eq_abs (f p)]
    exact mul_le_mul_of_nonneg_right (hf p (mem_univ _)) (norm_nonneg _)

theorem integrable_translated_clip (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (g : ℝ → ℝ) (hg : Measurable g) (hi : ∀ x y, IntervalIntegrable g volume x y)
    (F : ℝ → ℝ → ℝ) (hF : ClipBound (Icc c d ×ˢ Icc a b) (fun p => F p.1 p.2)) :
    IntervalIntegrable (fun t => ∫ s in a..b, g (s+t)*F t s) volume c d := by
  obtain ⟨hm,C,hC,hF⟩ := hF
  let M := (∫ x in a+c..b+d, ‖g x‖)*C
  apply ClipBound.interval _ _ hcd
  have hmeas : Measurable (fun p : ℝ × ℝ => g (p.2+p.1)*F p.1 p.2) :=
    (hg.comp (measurable_snd.add measurable_fst)).mul hm
  refine ⟨?_,max M 0,le_max_right _ _,?_⟩
  · simp_rw [intervalIntegral.integral_of_le hab]
    exact (hmeas.stronglyMeasurable.integral_prod_right').measurable
  intro t ht
  have hI : IntervalIntegrable (fun x => g (x+t)) volume a b := by
    simpa using (hi (a+t) (b+t)).comp_add_right t
  apply le_trans _ (le_max_left _ _)
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hI.norm.mul_const C)).trans ?_
  · filter_upwards with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hF (t,x) ⟨ht,Ioc_subset_Icc_self hx⟩)
      (norm_nonneg _)
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_add_right (fun x => ‖g x‖)]
  exact mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_interval
    (by linarith [ht.1] : a+c ≤ a+t) (by linarith : a+t ≤ b+t) (by linarith [ht.2] : b+t ≤ b+d)
    (Filter.Eventually.of_forall fun x => norm_nonneg _) (hi _ _).norm) hC
end
end WindowMerge
