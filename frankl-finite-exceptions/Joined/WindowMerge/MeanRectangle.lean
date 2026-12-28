module

public import Joined.WindowMerge.PathMixtureIntegral
public import Joined.WindowMerge.WeightedRectangle

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section

theorem mean_rectangle {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (a b c d h δ M : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (hh : 2 < h) (hδ : 0 ≤ δ)
    (hA : ∀ x, X x ∈ Icc a b) (hB : ∀ x, Y x ∈ Icc c d)
    (K : ℝ → ℝ → ℝ) (hK : rectBound a b c d K)
    (hk : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc c d,
      |K t s| ≤ δ*measuredCutoffSpread μ X s*measuredCutoffSpread μ Y t)
    (hM : M = ∫ t in c..d, ∫ s in a..b, K t s) :
    let mx := ∫ x, X x ∂μ
    let my := ∫ x, Y x ∂μ
    |M| ≤ δ*(2+4/(h-2))^2*(∫ x, |X x-mx|^h ∂μ)^(1/h)*(∫ y, |Y y-my|^h ∂μ)^(1/h) := by
  intro mx my
  let D (t s : ℝ) := if t ∈ Ioc c d ∧ s ∈ Ioc a b then K t s else 0
  have hD : ClipBound univ (fun p : ℝ × ℝ => D p.1 p.2) := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc c d ∧ p.2 ∈ Ioc a b} :=
      (measurable_fst measurableSet_Ioc).inter (measurable_snd measurableSet_Ioc)
    obtain ⟨hk,C,hC,hb⟩ := hK
    refine ⟨Measurable.ite hm hk measurable_const,C,hC,fun p _ => ?_⟩
    dsimp only [D]
    split
    · rename_i hp
      exact hb p ⟨Ioc_subset_Icc_self hp.1,Ioc_subset_Icc_self hp.2⟩
    simpa using hC
  have hi (t) : IntervalIntegrable (D t) volume a b :=
    ClipBound.interval a b hab (hD.comp (fun s => (t,s)) (measurable_const.prodMk measurable_id)
      (fun _ _ => mem_univ _))
  have hj : IntervalIntegrable (fun t => ∫ s in a..b, D t s) volume c d :=
    ClipBound.interval c d hcd (ClipBound.interval_average _ a b hab D
      ⟨hD.1,by obtain ⟨C,hC,h⟩ := hD.2; exact ⟨C,hC,fun p _ => h p (mem_univ _)⟩⟩)
  have he : M = ∫ t in c..d, ∫ s in a..b, D t s := by
    rw [hM]
    simp_rw [intervalIntegral.integral_of_le hcd,intervalIntegral.integral_of_le hab]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    simp only [D,ite_eq_left (And.intro ht hs)]
  have hbnd (t) (_ : t ∈ Icc c d) (s) (_ : s ∈ Icc a b) :
      |D t s| ≤ δ*measuredCutoffSpread μ Y t*measuredCutoffSpread μ X s := by
    unfold D
    split
    · rename_i h
      rw [mul_right_comm]
      exact hk s h.2 t h.1
    rw [abs_zero]
    unfold measuredCutoffSpread
    positivity
  have hmi (Z : Ω → ℝ) (hZ : Measurable Z) (l u m : ℝ) (hz : ∀ x, Z x ∈ Icc l u) :
      Integrable (fun x => |Z x-m|^h) μ :=
    (ClipBound.continuous_read univ l u (fun z => |z-m|^h)
      (by
          have : 0 ≤ h := by linarith
          exact (continuous_id.sub continuous_const).abs.rpow_const (fun _ => Or.inr this)) Z hZ (fun x _ => hz x)).all_integrable μ
  have H := measured_split_mean_exact_norms μ μ Y X hY hX c d a b my mx h δ 0 M hcd hab hδ hh
    (Filter.Eventually.of_forall hB) (Filter.Eventually.of_forall hA)
    (hmi _ hY _ _ my hB) (hmi _ hX _ _ mx hA) D hi hj hbnd (by rw [← he]; simp)
  simpa only [add_zero,mul_right_comm _ ((∫ y, |Y y-my|^h ∂μ)^(1/h))] using H
end
end WindowMerge
