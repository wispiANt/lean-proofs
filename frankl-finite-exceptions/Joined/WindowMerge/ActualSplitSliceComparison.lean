module

public import Joined.WindowMerge.StartCovarianceDifference

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

open scoped Classical in
def actualMixedKernelSlot {n : ℕ} (i : Fin (n+1)) (v : Fin 3 → ℝ) (κ t : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (B : (Fin (n+1) → Fin 3) → ℝ)
    (z : Fin n → StartOneTriple) (s : ℝ) : ℝ :=
  let F (x : Fin (n+1) → Fin 3) : ℝ := if A x then 1 else 0
  let U := startATestInSlot i F z s
  let V := startBTestInSlot i B z t s
  (∑ e : StartLetters, κ*max (v (e tripleFirst)-v (e tripleSecond)) 0*(U (e tripleFirst)-U (e tripleSecond))*(V (e tripleSecond)-V (e tripleThird))) /
    (Fintype.card StartLetters:ℝ)

open scoped Classical in
def actualSlotJumpObservable {n : ℕ} (i : Fin (n+1)) (b u t : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (B : (Fin (n+1) → Fin 3) → ℝ)
    (W : ℝ → ℝ) (z : Fin n → StartOneTriple) : StartOneTriple → ℝ :=
  let F (x : Fin (n+1) → Fin 3) : ℝ := if A x then 1 else 0
  let U := startATestInSlot i F z
  let V := startBTestInSlot i B z t
  startJumpObservable
    (fun e => (Ioc b u).indicator (fun r => W r*U r (e tripleSecond)*(V r (e tripleFirst)-V r (e tripleSecond))))
    (fun e => (Ioc (b+t) (u+t)).indicator
      (fun r => W (r-t)*U (r-t) (e tripleFirst)*(V (r-t) (e tripleThird)-V (r-t) (e tripleSecond))))

open scoped Classical in
theorem actual_split_slice_comparison_integral {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R b u t p : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (B : (Fin (n+1) → Fin 3) → ℝ)
    (W W' : ℝ → ℝ) (hLR : L ≤ R) (hκ : 0 ≤ κ) (hbu : b ≤ u)
    (hAB : Ioc b u ⊆ Ioc L R) (hBO : Ioc (b+t) (u+t) ⊆ Ioc L R)
    (hu : ∀ j, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v j) κ L R (e 0) (e 1) (e 2))
    (hw : Measurable W) (hd : ∀ a b, IntervalIntegrable W' volume a b → (∫ s in a..b, W' s) = W b-W a) (hi : IntervalIntegrable W' volume b u) :
    let μ (i : Fin (n+1)) := startOneTripleMeasure (v i) κ L R
    let ν := Measure.pi μ
    let νᵢ (i : Fin (n+1)) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    let C (x : Fin (n+1) → StartOneTriple) := actualStartCutoff A x b u
    let P (x : Fin (n+1) → StartOneTriple) (s : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    let F (y : Fin (n+1) → Fin 3) : ℝ := if A y then 1 else 0
    let U i z := startATestInSlot i F z
    let V i z := startBTestInSlot i B z t
    (∀ᵐ x ∂ν, Antitone (fun s => A (fun j => startOneTripleAStrict (x j) s))) →
    (∀ i z a, Measurable (fun s => U i z s a)) →
    (∀ i z a, Measurable (fun s => V i z s a)) →
    (∀ i z, ∀ a c d : Fin 3,
      IntervalIntegrable (fun s => W s*U i z s a*(V i z s c-V i z s d)) volume b u) →
    (∀ i, Integrable (fun q : StartOneTriple × (Fin n → StartOneTriple) =>
      actualSlotJumpObservable i b u t A B W q.2 q.1) ((μ i).prod (νᵢ i))) →
    (∀ i, Integrable (fun q : (Fin n → StartOneTriple) × ℝ =>
      W q.2 * actualMixedKernelSlot i (v i) κ t A B q.1 q.2)
      ((νᵢ i).prod (volume.restrict (Ioc b u)))) →
    Integrable (fun q : (Fin (n+1) → StartOneTriple) × ℝ => if q.2 ≤ C q.1 then W' q.2 else 0)
      (ν.prod (volume.restrict (Ioc b u))) →
    Integrable (fun q : (Fin (n+1) → StartOneTriple) × ℝ => if q.2 ≤ C q.1 then W' q.2*P q.1 q.2 else 0)
      (ν.prod (volume.restrict (Ioc b u))) →
    Integrable (fun x => P x b) ν → (∫ x, P x b ∂ν) = p →
    (∫ x, W (C x)*P x (C x) ∂ν)-p*(∫ x, W (C x) ∂ν) =
      (∫ s in b..u, W' s*((∫ x, if s ≤ C x then P x s else 0 ∂ν) -
        p*(∫ x, if s ≤ C x then 1 else 0 ∂ν))) +
      ∑ i, ∫ s in b..u, ∫ z, W s*actualMixedKernelSlot i (v i) κ t A B z s ∂νᵢ i := by
  intro μ ν νᵢ C P F U V hA hU hV hI hG hD hR hP hC hp
  haveI (i : Fin (n+1)) : IsProbabilityMeasure (μ i) :=
    start_one_triple_probability (v i) κ L R hLR hκ (hu i)
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi μ))
  let J (i : Fin (n+1)) (x : Fin (n+1) → StartOneTriple) :=
    let s := mergeRelativeMarkTime t (x i)
    if (x i).2.1 ≠ 0 ∧ s ∈ Ioc b u ∧ s < C x then
      W s*startBJumpValue x B t i else 0
  have hJ (i : Fin (n+1)) : Integrable (J i) ν := by
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => StartOneTriple) i
    have he : MeasurePreserving E ν ((μ i).prod (νᵢ i)) :=
      measurePreserving_piFinSuccAbove μ i
    have hg := he.integrable_comp_of_integrable (hG i)
    have hEq : (fun x => actualSlotJumpObservable i b u t A B W
      (fun j => x (i.succAbove j)) (x i)) =ᵐ[ν] J i :=
      actual_start_jump_cutoff_term_ae i v κ L R A B W b u t hA
    exact hg.congr hEq
  have hparts := actual_start_slice_expectation_integral v κ L R b u t A B W W' hbu hd hi hC hJ hP
  have hcut : ∀ᵐ x ∂ν, C x ∈ Icc b u :=
    Filter.Eventually.of_forall fun _ => parent_clip_cutoff_mem _ b u hbu
  rw [start_slice_covariance_difference_integral ν C P b u p (∑ i, ∫ x, J i x ∂ν) hbu W W' hd hi hcut hR hP hp hparts]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact actual_cutoff_jump_kernel i v κ L R b u t A B W hLR hκ hbu hAB hBO hu hw
    hA (hU i) (hV i) (hI i) (hG i) (hD i)


open scoped Classical in
/-- In a fixed relative-time slice, the actual joint path read
minus its independent reference equals the integrated covariance
and the mixed jump kernel of the actual triple product. -/
theorem actual_split_slice_comparison {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R b u t p : ℝ)
    (A : (Fin (n+1) → Fin 3) → Prop) (B : (Fin (n+1) → Fin 3) → ℝ)
    (W W' : ℝ → ℝ) (hLR : L ≤ R) (hκ : 0 ≤ κ) (hbu : b ≤ u)
    (hAB : Ioc b u ⊆ Ioc L R) (hBO : Ioc (b+t) (u+t) ⊆ Ioc L R)
    (hu : ∀ j, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v j) κ L R (e 0) (e 1) (e 2))
    (hd : ∀ s, HasDerivAt W (W' s) s) (hi : IntervalIntegrable W' volume b u) :
    let μ (i : Fin (n+1)) := startOneTripleMeasure (v i) κ L R
    let ν := Measure.pi μ
    let νᵢ (i : Fin (n+1)) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    let C (x : Fin (n+1) → StartOneTriple) := actualStartCutoff A x b u
    let P (x : Fin (n+1) → StartOneTriple) (s : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    let F (y : Fin (n+1) → Fin 3) : ℝ := if A y then 1 else 0
    let U i z := startATestInSlot i F z
    let V i z := startBTestInSlot i B z t
    (∀ᵐ x ∂ν, Antitone (fun s => A (fun j => startOneTripleAStrict (x j) s))) →
    (∀ i z a, Measurable (fun s => U i z s a)) →
    (∀ i z a, Measurable (fun s => V i z s a)) →
    (∀ i z, ∀ a c d : Fin 3,
      IntervalIntegrable (fun s => W s*U i z s a*(V i z s c-V i z s d)) volume b u) →
    (∀ i, Integrable (fun q : StartOneTriple × (Fin n → StartOneTriple) =>
      actualSlotJumpObservable i b u t A B W q.2 q.1) ((μ i).prod (νᵢ i))) →
    (∀ i, Integrable (fun q : (Fin n → StartOneTriple) × ℝ =>
      W q.2 * actualMixedKernelSlot i (v i) κ t A B q.1 q.2)
      ((νᵢ i).prod (volume.restrict (Ioc b u)))) →
    Integrable (fun q : (Fin (n+1) → StartOneTriple) × ℝ => if q.2 ≤ C q.1 then W' q.2 else 0)
      (ν.prod (volume.restrict (Ioc b u))) →
    Integrable (fun q : (Fin (n+1) → StartOneTriple) × ℝ => if q.2 ≤ C q.1 then W' q.2*P q.1 q.2 else 0)
      (ν.prod (volume.restrict (Ioc b u))) →
    Integrable (fun x => P x b) ν → (∫ x, P x b ∂ν) = p →
    (∫ x, W (C x)*P x (C x) ∂ν)-p*(∫ x, W (C x) ∂ν) =
      (∫ s in b..u, W' s*((∫ x, if s ≤ C x then P x s else 0 ∂ν) -
        p*(∫ x, if s ≤ C x then 1 else 0 ∂ν))) +
      ∑ i, ∫ s in b..u, ∫ z, W s*actualMixedKernelSlot i (v i) κ t A B z s ∂νᵢ i := by
  exact actual_split_slice_comparison_integral v κ L R b u t p A B W W' hLR hκ hbu hAB hBO hu
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).measurable
    (fun a b h => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) h) hi

end
end WindowMerge
