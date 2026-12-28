module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Joined.WindowMerge.MeasuredCutoffMoment

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

private theorem measured_spread_analysis {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (l r : ℝ) (hX : ∀ᵐ x ∂μ, X x ∈ Icc l r) :
    Measurable (measuredCutoffSpread μ X) ∧
      (∀ z, 0 ≤ measuredCutoffSpread μ X z ∧ measuredCutoffSpread μ X z ≤ 1) ∧
      (∀ z, z < l ∨ r < z → measuredCutoffSpread μ X z = 0) := by
  let T := measuredCutoffTail μ X
  have hT : Measurable T := by
    apply Antitone.measurable
    intro a b hab
    exact measureReal_mono (fun _ h => hab.trans h)
  refine ⟨Real.continuous_sqrt.measurable.comp (hT.mul (measurable_const.sub hT)),?_,?_⟩
  · intro z
    refine ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one⟩
    change T z*(1-T z) ≤ 1
    nlinarith [sq_nonneg (T z-1/2)]
  · intro z hz
    by_cases hzl : z < l
    · have he : ∀ᵐ x ∂μ, x ∈ {x | z ≤ X x} := hX.mono fun x hx => hzl.le.trans hx.1
      have hEq : ({x | z ≤ X x} : Set Ω) =ᵐ[μ] univ :=
        he.mono (fun _ h => iff_true_intro h)
      have hmass : μ {x | z ≤ X x} = 1 := (measure_congr hEq).trans (measure_univ)
      simp [measuredCutoffSpread,measuredCutoffTail,measureReal_def,hmass]
    · have hzr : r < z := hz.resolve_left hzl
      have he : ∀ᵐ x ∂μ, x ∉ {x | z ≤ X x} :=
        hX.mono fun x hx => not_le_of_gt (hx.2.trans_lt hzr)
      have hmass : μ {x | z ≤ X x} = 0 := by simpa only [ae_iff,not_not,mem_setOf_eq] using he
      simp [measuredCutoffSpread,measuredCutoffTail,measureReal_def,hmass]

/-- The measured survival spread integrates on any clip with the
same explicit centered-moment coefficient. -/
theorem measured_cutoff_spread_interval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (l r m s p L R : ℝ) (hLR : L ≤ R) (hclip : ∀ᵐ x ∂μ, X x ∈ Icc l r)
    (hs : 0 < s) (hp : 2 < p) (hM : Integrable (fun x => |X x-m|^p) μ)
    (hbound : (∫ x, |X x-m|^p ∂μ) ≤ s^p) :
    (∫ z in L..R, measuredCutoffSpread μ X z) ≤ (2+4/(p-2))*s := by
  let A := measuredCutoffSpread μ X
  obtain ⟨hAm,hAb,hAz⟩ := measured_spread_analysis μ X l r hclip
  have hAn z := (hAb z).1
  have hAi (a b : ℝ) : IntervalIntegrable A volume a b := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_const (c := (1:ℝ)) (a := a) (b := b)).def'.mono'
      hAm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hAn x)]
        exact (hAb x).2)
  let B := |l-m|+|r-m|+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let M := (Ioc (0:ℝ) B).indicator (fun _ => (1:ℝ))
  have hM' : Integrable M volume := (integrable_indicator_iff measurableSet_Ioc).2
    (intervalIntegrable_const (a := (0:ℝ)) (b := B) (c := (1:ℝ))).1
  have hp₀ (z : ℝ) (hz : B < z) : A (m+z) = 0 := hAz (m+z) (Or.inr (by
    dsimp only [B] at hz
    linarith only [hz,abs_nonneg (l-m),le_abs_self (r-m)]))
  have hm₀ (z : ℝ) (hz : B < z) : A (m-z) = 0 := hAz (m-z) (Or.inl (by
    dsimp only [B] at hz
    linarith only [hz,abs_nonneg (r-m),neg_le_abs (l-m)]))
  have hi (f : ℝ → ℝ) (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
      (hz : ∀ x > B, f x = 0) : IntegrableOn f (Ioi (0:ℝ)) := by
    refine hM'.integrableOn.mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (h₀ x)]
    by_cases hxB : x ≤ B
    · simpa only [M,indicator_of_mem (show x ∈ Ioc (0:ℝ) B from ⟨hx,hxB⟩)] using h₁ x
    · simp [M,hz _ (lt_of_not_ge hxB),hxB]
  have hpos := hi (fun x => A (m+x)) (hAm.comp (measurable_const.add measurable_id))
    (fun x => hAn _) (fun _ => (hAb _).2) hp₀
  have hneg := hi (fun x => A (m-x)) (hAm.comp (measurable_const.sub measurable_id))
    (fun x => hAn _) (fun _ => (hAb _).2) hm₀
  let a := min L m
  let b := max R m
  have ha : a ≤ m := min_le_right _ _
  have hb : m ≤ b := le_max_right _ _
  have ha' : (∫ x in a..m, A x) = ∫ x in 0..m-a, A (m-x) := by
    conv_rhs => enter [1,x]; rw [sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_neg (f := fun x => A (m+x)),
      intervalIntegral.integral_comp_add_left,neg_zero,add_zero,show m + (-(m-a)) = a by ring]
  have hb' : (∫ x in m..b, A x) = ∫ x in 0..b-m, A (m+x) := by
    rw [intervalIntegral.integral_comp_add_left,add_zero,show m+(b-m)=b by ring]
  have ha'' : (∫ x in 0..m-a, A (m-x)) ≤ ∫ x in Ioi 0, A (m-x) := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr ha)]
    exact setIntegral_mono_set hneg (Filter.Eventually.of_forall fun _ => hAn _)
      (Filter.Eventually.of_forall fun _ h => h.1)
  have hb'' : (∫ x in 0..b-m, A (m+x)) ≤ ∫ x in Ioi 0, A (m+x) := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hb)]
    exact setIntegral_mono_set hpos (Filter.Eventually.of_forall fun _ => hAn _)
      (Filter.Eventually.of_forall fun _ h => h.1)
  refine (intervalIntegral.integral_mono_interval (min_le_left _ _) hLR (le_max_left _ _)
    (Filter.Eventually.of_forall hAn) (hAi a b)).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hAi a m) (hAi m b),ha',hb']
  exact ((add_le_add ha'' hb'').trans_eq (add_comm _ _)).trans
    (measured_cutoff_spread_rays μ X hX m s p hs hp hM hbound)

/-- The measured split mean is bounded by the product of the child
centered moment scales whenever the actual mixed kernel is bounded
by their survival spreads. -/
theorem measured_split_mean {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (L R U V mx my sx sy p δ ε M : ℝ)
    (hLR : L ≤ R) (hUV : U ≤ V) (hδ : 0 ≤ δ) (hpx : 2 < p) (hsx : 0 < sx) (hsy : 0 < sy)
    (hcX : ∀ᵐ x ∂μ, X x ∈ Icc L R) (hcY : ∀ᵐ y ∂ν, Y y ∈ Icc U V)
    (hMiX : Integrable (fun x => |X x-mx|^p) μ) (hMiY : Integrable (fun y => |Y y-my|^p) ν)
    (hMX : (∫ x, |X x-mx|^p ∂μ) ≤ sx^p) (hMY : (∫ y, |Y y-my|^p ∂ν) ≤ sy^p)
    (D : ℝ → ℝ → ℝ) (hD : ∀ s, IntervalIntegrable (D s) volume U V)
    (hI : IntervalIntegrable (fun s => ∫ t in U..V, D s t) volume L R)
    (hDb : ∀ s ∈ Icc L R, ∀ t ∈ Icc U V,
      |D s t| ≤ δ*measuredCutoffSpread μ X s*measuredCutoffSpread ν Y t)
    (hid : |M-(∫ s in L..R, ∫ t in U..V, D s t)| ≤ ε) :
    |M| ≤ δ*(2+4/(p-2))^2*sx*sy+ε := by
  let A := measuredCutoffSpread μ X
  let B := measuredCutoffSpread ν Y
  let AX := ∫ s in L..R, A s
  let BY := ∫ t in U..V, B t
  let C := 2+4/(p-2)
  have hXb : AX ≤ C*sx := measured_cutoff_spread_interval μ X hX L R mx sx p L R hLR hcX hsx hpx hMiX hMX
  have hYb : BY ≤ C*sy := measured_cutoff_spread_interval ν Y hY U V my sy p U V hUV hcY hsy hpx hMiY hMY
  obtain ⟨hA,hA₀,_⟩ := measured_spread_analysis μ X L R hcX
  obtain ⟨hB,hB₀,_⟩ := measured_spread_analysis ν Y U V hcY
  have hInt (a b : ℝ) (T : ℝ → ℝ) (hm : Measurable T) (ht : ∀ x, 0 ≤ T x ∧ T x ≤ 1) :
      IntervalIntegrable T volume a b := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_const (c := (1:ℝ)) (a := a) (b := b)).def'.mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (ht x).1]; exact (ht x).2)
  have hAX₀ : 0 ≤ AX := intervalIntegral.integral_nonneg hLR fun _ _ => Real.sqrt_nonneg _
  have hBY₀ : 0 ≤ BY := intervalIntegral.integral_nonneg hUV fun _ _ => Real.sqrt_nonneg _
  have hrow (s : ℝ) (hs : s ∈ Icc L R) : |∫ t in U..V, D s t| ≤ δ*A s*BY := by
    refine (intervalIntegral.abs_integral_le_integral_abs hUV).trans ?_
    have hiB := (hInt U V B hB hB₀).const_mul (δ*A s)
    refine (intervalIntegral.integral_mono_on hUV (hD s).abs hiB (hDb s hs)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
  have hmain : |∫ s in L..R, ∫ t in U..V, D s t| ≤ δ*AX*BY := by
    refine (intervalIntegral.abs_integral_le_integral_abs hLR).trans ?_
    have hiA := ((hInt L R A hA hA₀).const_mul δ).mul_const BY
    refine (intervalIntegral.integral_mono_on hLR hI.abs hiA hrow).trans_eq ?_
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  have hval : δ*AX*BY ≤ δ*C^2*sx*sy :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hXb hδ) hYb hBY₀
      (mul_nonneg hδ (hAX₀.trans hXb))).trans_eq (by ring)
  let a := ∫ s in L..R, ∫ t in U..V, D s t
  calc
    |M| = |a+(M-a)| := by ring_nf
    _ ≤ |a|+|M-a| := abs_add_le _ _
    _ ≤ _ := add_le_add (hmain.trans hval) hid


open Filter Topology in
/-- Exact child norms, including a constant child. Approach both norms
from above so no division by a vanishing centered moment is needed. -/
theorem measured_split_mean_exact_norms {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (L R U V mx my p δ ε M : ℝ)
    (hLR : L ≤ R) (hUV : U ≤ V) (hδ : 0 ≤ δ) (hpx : 2 < p)
    (hcX : ∀ᵐ x ∂μ, X x ∈ Icc L R) (hcY : ∀ᵐ y ∂ν, Y y ∈ Icc U V)
    (hMiX : Integrable (fun x => |X x-mx|^p) μ) (hMiY : Integrable (fun y => |Y y-my|^p) ν)
    (D : ℝ → ℝ → ℝ) (hD : ∀ s, IntervalIntegrable (D s) volume U V)
    (hI : IntervalIntegrable (fun s => ∫ t in U..V, D s t) volume L R)
    (hDb : ∀ s ∈ Icc L R, ∀ t ∈ Icc U V,
      |D s t| ≤ δ*measuredCutoffSpread μ X s*measuredCutoffSpread ν Y t)
    (hid : |M-(∫ s in L..R, ∫ t in U..V, D s t)| ≤ ε) :
    let sx := (∫ x, |X x-mx|^p ∂μ)^(1/p)
    let sy := (∫ y, |Y y-my|^p ∂ν)^(1/p)
    |M| ≤ δ*(2+4/(p-2))^2*sx*sy+ε := by
  intro sx sy
  have hp : 0 < p := by linarith
  have hn (x : ℝ) (hx : 0 ≤ x) (t : ℝ) (ht : 0 < t) : x ≤ (x^(1/p)+t)^p := by
    calc
      x = (x^(1/p))^p := by
        rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hx _) (le_add_of_nonneg_right ht.le) hp.le
  have hx : 0 ≤ ∫ x, |X x-mx|^p ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hy : 0 ≤ ∫ y, |Y y-my|^p ∂ν := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hsx : 0 ≤ sx := Real.rpow_nonneg hx _
  have hsy : 0 ≤ sy := Real.rpow_nonneg hy _
  let F (t : ℝ) := δ*(2+4/(p-2))^2*(sx+t)*(sy+t)+ε
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) :=
    (show Continuous F by unfold F; fun_prop).continuousWithinAt
  have hb : |M| ≤ F 0 := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    exact measured_split_mean μ ν X Y hX hY L R U V mx my (sx+t) (sy+t) p δ ε M
      hLR hUV hδ hpx (by positivity) (by positivity) hcX hcY hMiX hMiY
      (hn _ hx t ht') (hn _ hy t ht') D hD hI hDb hid
  simpa only [F, add_zero] using hb

end
end WindowMerge
