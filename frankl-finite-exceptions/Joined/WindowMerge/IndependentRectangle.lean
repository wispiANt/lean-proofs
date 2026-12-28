module

public import Joined.WindowMerge.RectangleMixture

@[expose] public section

open MeasureTheory Set Classical
namespace WindowMerge
noncomputable section

theorem rectBound_average {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (a b c d : ℝ) (P : ℝ → ℝ → Ω → Prop)
    (hm : MeasurableSet {p : (ℝ × ℝ) × Ω | P p.1.1 p.1.2 p.2}) :
    rectBound a b c d (fun t s => ∫ x, if P t s x then 1 else 0 ∂ν) :=
  ClipBound.average (Icc c d ×ˢ Icc a b) univ ν (Filter.Eventually.of_forall fun _ => mem_univ _)
    (fun p x => if P p.1 p.2 x then 1 else 0) (ClipBound.test _ _ hm)

set_option maxHeartbeats 500000 in
theorem independent_rectangle {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (P : Ω' → ℝ → Prop) (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hX : Measurable X) (hx : ∀ x, X x ∈ Icc a b)
    (hP : MeasurableSet {q : Ω' × ℝ | P q.1 q.2}) (hp : ∀ᵐ x ∂ν, Antitone (P x))
    (φ φ' : ℝ → ℝ) (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval φ' a b) :
    let Y (y : Ω') := parentClipCutoff (P y) c d
    let q (t : ℝ) := ∫ y, if P y t then (1:ℝ) else 0 ∂ν
    let p (s : ℝ) := ∫ x, if s ≤ X x then (1:ℝ) else 0 ∂μ
    Measurable Y →
    (∫ z, φ (X z.1+Y z.2) ∂μ.prod ν) = (∫ x, φ (X x+c) ∂μ) +
      (∫ t in c..d, φ' (a+t)*q t) +
      mergeRectangle a b c d (deriv φ') (fun t s => q t*p s) := by
  intro Y q p hY
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hc' : Continuous φ' := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (hac (x-1) (x+1)).continuousOn.continuousAt
    rw [uIcc_of_le (by linarith : x-1 ≤ x+1)]
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hq : ClipBound univ q :=
    ClipBound.average _ univ ν (Filter.Eventually.of_forall fun _ => mem_univ _)
      (fun t y => if P y t then 1 else 0)
      (ClipBound.test _ _ ((measurable_snd.prodMk measurable_fst) hP))
  have hq' : rectBound a b c d (fun t _ => q t) :=
    hq.comp _ measurable_fst (fun _ _ => mem_univ _)
  have hp' : rectBound a b c d (fun _ s => p s) :=
    rectBound_average μ a b c d (fun _ s x => s ≤ X x)
      (measurableSet_le measurable_fst.snd (hX.comp measurable_snd))
  have hg := measurable_deriv φ'
  have hi (x y) := (hac x y).intervalIntegrable_deriv
  have hR := integrable_translated_clip a b c d hab hcd _ hg hi
    (fun t s => q t*p s) (hq'.mul hp')
  have hL : IntervalIntegrable (fun t => φ' (a+t)*q t) volume c d :=
    ClipBound.interval _ _ hcd ((ClipBound.continuous_read (Icc c d) (a+c) (a+d) φ' hc' _
      (measurable_const.add measurable_id) (fun t ht => ⟨add_le_add le_rfl ht.1,add_le_add le_rfl ht.2⟩)).mul
      (hq.comp id measurable_id (fun _ _ => mem_univ _)))
  have hbase : Integrable (fun x => φ (X x+c)) μ :=
    (ClipBound.continuous_read univ (a+c) (b+c) φ hc _ (hX.add measurable_const)
      (fun x _ => ⟨add_le_add (hx x).1 le_rfl,add_le_add (hx x).2 le_rfl⟩)).all_integrable μ
  have hI : Integrable (fun z : (Ω × Ω') × ℝ =>
      if z.2 ≤ Y z.1.2 then φ' (X z.1.1+z.2) else 0)
      ((μ.prod ν).prod (volume.restrict (Ioc c d))) := by
    let S := (univ : Set (Ω × Ω')) ×ˢ Icc c d
    have hF := ClipBound.continuous_read S (a+c) (b+d) φ' hc' _
      ((hX.comp measurable_fst.fst).add measurable_snd) (fun z hz =>
        ⟨add_le_add (hx z.1.1).1 hz.2.1,add_le_add (hx z.1.1).2 hz.2.2⟩)
    have hT := ClipBound.test S (fun z => z.2 ≤ Y z.1.2)
      (measurableSet_le measurable_snd (hY.comp measurable_fst.snd))
    have hs : ∀ᵐ z ∂(μ.prod ν).prod (volume.restrict (Ioc c d)), z ∈ S := by
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ.prod ν)).ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := c) (b := d)))] with z hz
      exact ⟨mem_univ _,Ioc_subset_Icc_self hz⟩
    simpa only [ite_mul,one_mul,zero_mul,Function.comp_apply,Pi.add_apply,id_eq] using
      (hT.mul hF).integrable _ hs
  have hh := random_split_cutoff_fubini (μ.prod ν) (fun z => X z.1) (fun z => Y z.2)
    c d hcd φ φ' hd (fun _ => parent_clip_cutoff_mem _ _ _ hcd)
    (fun _ => (hc'.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
    (measurePreserving_fst.integrable_comp_of_integrable hbase) hI
  have hbase' : (∫ z, φ (X z.1+c) ∂μ.prod ν) = ∫ x, φ (X x+c) ∂μ := by
    simpa using integral_fun_fst (μ := μ) (ν := ν) (fun x => φ (X x+c))
  rw [hh,hbase',mergeRectangle,add_assoc,← intervalIntegral.integral_add hL hR]
  congr 1
  simp_rw [intervalIntegral.integral_of_le hcd]
  apply integral_congr_ae
  have he := cutoff_pass_slice_ae_supported ν P c d hcd hp hY hP (fun _ _ => (1:ℝ))
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t ht htc
  have he' : (∫ z, if t ≤ Y z.2 then φ' (X z.1+t) else 0 ∂μ.prod ν) =
      q t*(∫ x, φ' (X x+t) ∂μ) := by
    have hu := integral_prod_mul (μ := μ) (ν := ν) (fun x => φ' (X x+t))
      (fun y => if t ≤ Y y then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at hu
    exact hu.trans (by unfold q; rw [mul_comm]; exact congrArg (· * _) ht)
  have hder : IntervalIntegrable (fun s => deriv φ' (s+t)) volume a b := by
    simpa using (hi (a+t) (b+t)).comp_add_right t
  have hwt := ClipBound.test (univ : Set (Ω × ℝ)) (fun z => z.2 ≤ X z.1)
    (measurableSet_le measurable_snd (hX.comp measurable_fst))
  have hw := integrable_clip_weight μ a b _ hder _ hwt
  simp only [ite_mul,one_mul,zero_mul] at hw
  have hv := cutoff_weight_expectation_integral μ X a b hab
    (Filter.Eventually.of_forall hx) (fun s => φ' (s+t)) (fun s => deriv φ' (s+t))
    (fun u v _ => by rw [intervalIntegral.integral_comp_add_right]; exact (hac _ _).integral_deriv_eq_sub)
    hder hw
  rw [he',hv,mul_add,mul_comm (q t) (φ' _),← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have heq (x : Ω) : (if s ≤ X x then deriv φ' (s+t) else 0) =
      deriv φ' (s+t)*(if s ≤ X x then 1 else 0) := by split <;> simp
  simp_rw [heq,integral_const_mul]
  unfold p
  ring
end
end WindowMerge
