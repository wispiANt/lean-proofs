module

public import Joined.WindowMerge.CutoffSurvivalIntegral

@[expose] public section

open scoped BigOperators Interval
open MeasureTheory Set

namespace WindowMerge

noncomputable section

def cutoffSurvivalSpread {X : Type*} [Fintype X] (w T : X → ℝ) (z : ℝ) : ℝ :=
  Real.sqrt (cutoffTail w T z*(1-cutoffTail w T z))

theorem cutoff_survival_spread_nonneg {X : Type*} [Fintype X] (w T : X → ℝ) (z : ℝ) :
    0 ≤ cutoffSurvivalSpread w T z := Real.sqrt_nonneg _

private theorem cutoff_spread_measurable {X : Type*} [Fintype X] (w T : X → ℝ) :
    Measurable (cutoffSurvivalSpread w T) := by
  have ht : Measurable (cutoffTail w T) := by
    unfold cutoffTail
    apply Finset.measurable_sum
    intro i _
    have h : (fun z : ℝ => w i*(if z ≤ T i then 1 else 0)) =
        (Iic (T i)).indicator (fun _ => w i) := by
      funext z
      by_cases hz : z ≤ T i <;> simp [hz]
    rw [h]
    exact measurable_const.indicator measurableSet_Iic
  exact Real.continuous_sqrt.measurable.comp (ht.mul (measurable_const.sub ht))

private theorem cutoff_spread_le_one {X : Type*} [Fintype X] (w T : X → ℝ) (z : ℝ) :
    cutoffSurvivalSpread w T z ≤ 1 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (cutoffTail w T z-1/2)])

private theorem cutoff_spread_interval_integrable {X : Type*} [Fintype X] (w T : X → ℝ)
    (L R : ℝ) : IntervalIntegrable (cutoffSurvivalSpread w T) volume L R := by
  rw [intervalIntegrable_iff]
  refine (intervalIntegrable_const (c := (1:ℝ)) (a := L) (b := R)).def'.mono'
    (cutoff_spread_measurable w T).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (cutoff_survival_spread_nonneg w T z)]
  exact cutoff_spread_le_one w T z

private theorem cutoff_spread_rays_integrable {X : Type*} [Fintype X]
    (w T : X → ℝ) (m : ℝ) (hn : ∑ i, w i = 1) :
    IntegrableOn (fun x => cutoffSurvivalSpread w T (m+x)) (Ioi (0:ℝ)) ∧
      IntegrableOn (fun x => cutoffSurvivalSpread w T (m-x)) (Ioi (0:ℝ)) := by
  let B := (∑ i, |T i-m|)+1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have ht (i : X) : |T i-m| < B := by
    have h : |T i-m| ≤ ∑ j, |T j-m| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (T j-m)) (Finset.mem_univ i)
    linarith only [h]
  have hplus (x : ℝ) (hx : B < x) : cutoffSurvivalSpread w T (m+x) = 0 := by
    have hz (i : X) : ¬ m+x ≤ T i := by linarith only [ht i,hx,le_abs_self (T i-m)]
    simp [cutoffSurvivalSpread,cutoffTail,hz]
  have hminus (x : ℝ) (hx : B < x) : cutoffSurvivalSpread w T (m-x) = 0 := by
    have hz (i : X) : m-x ≤ T i := by linarith only [ht i,hx,neg_le_abs (T i-m)]
    simp [cutoffSurvivalSpread,cutoffTail,hz,hn]
  let D := (Ioc (0:ℝ) B).indicator (fun _ => (1:ℝ))
  have hD : Integrable D volume :=
    (integrable_indicator_iff measurableSet_Ioc).2
      (intervalIntegrable_const (a := (0:ℝ)) (b := B) (c := (1:ℝ))).1
  have haux (φ : ℝ → ℝ) (hφ : Measurable φ) (hzero : ∀ x, B < x → φ x = 0)
      (h₀ : ∀ x, 0 ≤ φ x) (h₁ : ∀ x, φ x ≤ 1) : IntegrableOn φ (Ioi (0:ℝ)) := by
    refine hD.integrableOn.mono' hφ.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (h₀ x)]
    by_cases hb : x ≤ B
    · simpa only [D,Set.indicator_of_mem (show x ∈ Ioc (0:ℝ) B from ⟨hx,hb⟩)] using h₁ x
    · simp [D,hzero _ (lt_of_not_ge hb),hb]
  exact ⟨haux _ ((cutoff_spread_measurable w T).comp (measurable_const.add measurable_id)) hplus
      (fun _ => cutoff_survival_spread_nonneg _ _ _) (fun _ => cutoff_spread_le_one _ _ _),
    haux _ ((cutoff_spread_measurable w T).comp (measurable_const.sub measurable_id)) hminus
      (fun _ => cutoff_survival_spread_nonneg _ _ _) (fun _ => cutoff_spread_le_one _ _ _)⟩

theorem cutoff_spread_interval_bound {X : Type*} [Fintype X] (w T : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (m s p L R : ℝ) (hLR : L ≤ R)
    (hs : 0 ≤ s) (hp : 2 < p) (hM : ∑ i, w i*|T i-m|^p ≤ s^p) :
    (∫ x in L..R, cutoffSurvivalSpread w T x) ≤ (2+4/(p-2))*s := by
  let A := cutoffSurvivalSpread w T
  let l := min L m
  let r := max R m
  have hl : l ≤ m := min_le_right _ _
  have hr : m ≤ r := le_max_right _ _
  have hal (a b : ℝ) : IntervalIntegrable A volume a b := cutoff_spread_interval_integrable w T a b
  have hAn (z : ℝ) : 0 ≤ A z := cutoff_survival_spread_nonneg w T z
  obtain ⟨hi₁,hi₂⟩ := cutoff_spread_rays_integrable w T m hn
  have hs₁ : (∫ x in m..r, A x) = ∫ x in 0..r-m, A (m+x) := by
    rw [intervalIntegral.integral_comp_add_left,add_zero,show m+(r-m)=r by ring]
  have hs₂ : (∫ x in l..m, A x) = ∫ x in 0..m-l, A (m-x) := by
    conv_rhs => enter [1,x]; rw [sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_neg (f := fun x => A (m+x)),
      intervalIntegral.integral_comp_add_left,neg_zero,add_zero,show m + (-(m-l)) = l by ring]
  have h₁ : (∫ x in 0..r-m, A (m+x)) ≤ ∫ x in Ioi 0, A (m+x) := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hr)]
    exact setIntegral_mono_set hi₁ (Filter.Eventually.of_forall (fun x => hAn (m+x)))
      (Filter.Eventually.of_forall fun x hx => hx.1)
  have h₂ : (∫ x in 0..m-l, A (m-x)) ≤ ∫ x in Ioi 0, A (m-x) := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hl)]
    exact setIntegral_mono_set hi₂ (Filter.Eventually.of_forall (fun x => hAn (m-x)))
      (Filter.Eventually.of_forall fun x hx => hx.1)
  refine (intervalIntegral.integral_mono_interval (min_le_left _ _) hLR (le_max_left _ _)
    (Filter.Eventually.of_forall hAn) (hal l r)).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hal l m) (hal m r),hs₁,hs₂]
  exact (add_le_add h₂ h₁).trans (by
    simpa only [A,cutoffSurvivalSpread,add_comm] using
      cutoff_sqrt_survival_integral w T hw hn m s p hs hp hM)

/-- Mean comparison from the signed split kernel identity. The cutoff
laws can differ, and their variance scales enter multiplicatively. -/
theorem split_mean_from_kernel {X Y : Type*} [Fintype X] [Fintype Y]
    (w Xval : X → ℝ) (q Yval : Y → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (hwn : ∑ i, w i = 1) (hqn : ∑ i, q i = 1)
    (mx my sx sy p L R U V δ err meanDifference : ℝ)
    (hδ : 0 ≤ δ) (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) (hp : 2 < p)
    (hLR : L ≤ R) (hUV : U ≤ V)
    (hX : ∑ i, w i*|Xval i-mx|^p ≤ sx^p)
    (hY : ∑ i, q i*|Yval i-my|^p ≤ sy^p)
    (D : ℝ → ℝ → ℝ)
    (hD : ∀ s, IntervalIntegrable (D s) volume U V)
    (hI : IntervalIntegrable (fun s => ∫ t in U..V, D s t) volume L R)
    (hDb : ∀ s ∈ Icc L R, ∀ t ∈ Icc U V,
      |D s t| ≤ δ*cutoffSurvivalSpread w Xval s*cutoffSurvivalSpread q Yval t)
    (hidentity : |meanDifference-(∫ s in L..R, ∫ t in U..V, D s t)| ≤ err) :
    |meanDifference| ≤ δ*(2+4/(p-2))^2*sx*sy+err := by
  let A := cutoffSurvivalSpread w Xval
  let B := cutoffSurvivalSpread q Yval
  let BX := (∫ s in L..R, A s)
  let BY := (∫ t in U..V, B t)
  let C := 2+4/(p-2)
  have hXb : BX ≤ C*sx := cutoff_spread_interval_bound w Xval hw hwn mx sx p L R hLR hsx hp hX
  have hYb : BY ≤ C*sy := cutoff_spread_interval_bound q Yval hq hqn my sy p U V hUV hsy hp hY
  have hX₀ : 0 ≤ BX := intervalIntegral.integral_nonneg hLR fun _ _ => Real.sqrt_nonneg _
  have hY₀ : 0 ≤ BY := intervalIntegral.integral_nonneg hUV fun _ _ => Real.sqrt_nonneg _
  have hrow (s : ℝ) (hs : s ∈ Icc L R) : |∫ t in U..V, D s t| ≤ δ*A s*BY := by
    refine (intervalIntegral.abs_integral_le_integral_abs hUV).trans ?_
    have hB := (cutoff_spread_interval_integrable q Yval U V).const_mul (δ*A s)
    refine (intervalIntegral.integral_mono_on hUV (hD s).abs hB (hDb s hs)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
  have hmain : |∫ s in L..R, ∫ t in U..V, D s t| ≤ δ*BX*BY := by
    refine (intervalIntegral.abs_integral_le_integral_abs hLR).trans ?_
    have hA := ((cutoff_spread_interval_integrable w Xval L R).const_mul δ).mul_const BY
    refine (intervalIntegral.integral_mono_on hLR hI.abs hA hrow).trans_eq ?_
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  have hval : δ*BX*BY ≤ δ*C^2*sx*sy := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hXb hδ) hYb hY₀
      (mul_nonneg hδ (hX₀.trans hXb))).trans_eq (by ring)
  have ht := abs_add_le (∫ s in L..R, ∫ t in U..V, D s t)
    (meanDifference-(∫ s in L..R, ∫ t in U..V, D s t))
  have he : (∫ s in L..R, ∫ t in U..V, D s t) + (meanDifference-(∫ s in L..R, ∫ t in U..V, D s t)) =
      meanDifference := by ring
  rw [he] at ht
  exact ht.trans (add_le_add (hmain.trans hval) hidentity)

end
end WindowMerge
