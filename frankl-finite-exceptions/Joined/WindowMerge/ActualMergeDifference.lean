module

public import Joined.WindowMerge.ActualSplitSliceComparison
public import Joined.WindowMerge.IntegratedSplitComparison

@[expose] public section

open MeasureTheory Set
open scoped Interval BigOperators

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

open scoped Classical in
theorem actual_merge_difference_supported {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R a₀ a₁ b₀ b₁ : ℝ)
    (A B : (Fin (n+1) → Fin 3) → Prop) (φ φ' φ'' : ℝ → ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hAB : Ioc a₀ a₁ ⊆ Ioc L R)
    (hBO : ∀ t ∈ Ioc b₀ b₁, Ioc (a₀+t) (a₁+t) ⊆ Ioc L R)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hc₁ : Continuous φ')
    (hd' : ∀ a b, IntervalIntegrable φ'' volume a b →
      (∫ z in a..b, φ'' z) = φ' b-φ' a) :
    let Ω := Fin (n+1) → StartOneTriple
    let μ (i : Fin (n+1)) := startOneTripleMeasure (v i) κ L R
    let ν := Measure.pi μ
    let νᵢ (i : Fin (n+1)) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    let X (x : Ω) := actualStartCutoff A x a₀ a₁
    let P (x : Ω) (s t : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    let Y (x : Ω) := parentClipCutoff (P x (X x)) b₀ b₁
    let Y₀ (y : Ω) := parentClipCutoff (P y a₀) b₀ b₁
    let F (y : Fin (n+1) → Fin 3) : ℝ := if A y then 1 else 0
    let G (y : Fin (n+1) → Fin 3) : ℝ := if B y then 1 else 0
    let U i z := startATestInSlot i F z
    let V i z t := startBTestInSlot i G z t
    let Q (t : ℝ) := ∫ s in a₀..a₁, φ'' (s+t)*
      ((∫ x, if s ≤ X x ∧ P x s t then 1 else 0 ∂ν) -
        (∫ y, if P y a₀ t then 1 else 0 ∂ν)*(∫ x, if s ≤ X x then 1 else 0 ∂ν))
    let D (t : ℝ) := ∑ i, ∫ s in a₀..a₁, ∫ z,
      φ' (s+t)*actualMixedKernelSlot i (v i) κ t A G z s ∂νᵢ i
    (∀ᵐ x ∂ν, Antitone (fun s => A (fun j => startOneTripleAStrict (x j) s))) →
    (∀ᵐ x ∂ν, Antitone (P x (X x))) → (∀ᵐ x ∂ν, Antitone (P x a₀)) →
    Measurable Y → Measurable Y₀ →
    MeasurableSet {q : Ω × ℝ | P q.1 (X q.1) q.2} →
    MeasurableSet {q : Ω × ℝ | P q.1 a₀ q.2} →
    (∀ x, IntervalIntegrable (fun t => φ' (X x+t)) volume b₀ b₁) →
    Integrable (fun x => φ (X x+b₀)) ν →
    Integrable (fun q : Ω × ℝ => if q.2 ≤ Y q.1 then φ' (X q.1+q.2) else 0)
      (ν.prod (volume.restrict (Ioc b₀ b₁))) →
    Integrable (fun q : (Ω × Ω) × ℝ => if q.2 ≤ Y₀ q.1.2 then φ' (X q.1.1+q.2) else 0)
      ((ν.prod ν).prod (volume.restrict (Ioc b₀ b₁))) →
    IntervalIntegrable Q volume b₀ b₁ → IntervalIntegrable D volume b₀ b₁ →
    (∀ i z a, Measurable (fun s => U i z s a)) →
    (∀ t ∈ Ioc b₀ b₁,
      IntervalIntegrable (fun s => φ'' (s+t)) volume a₀ a₁ ∧
      (∀ i z a, Measurable (fun s => V i z t s a)) ∧
      (∀ i z, ∀ a c d : Fin 3,
        IntervalIntegrable (fun s => φ' (s+t)*U i z s a*(V i z t s c-V i z t s d)) volume a₀ a₁) ∧
      (∀ i, Integrable (fun q : StartOneTriple × (Fin n → StartOneTriple) =>
        actualSlotJumpObservable i a₀ a₁ t A G (fun s => φ' (s+t)) q.2 q.1)
        ((μ i).prod (νᵢ i))) ∧
      (∀ i, Integrable (fun q : (Fin n → StartOneTriple) × ℝ =>
        φ' (q.2+t)*actualMixedKernelSlot i (v i) κ t A G q.1 q.2)
        ((νᵢ i).prod (volume.restrict (Ioc a₀ a₁)))) ∧
      Integrable (fun q : Ω × ℝ => if q.2 ≤ X q.1 then φ'' (q.2+t) else 0)
        (ν.prod (volume.restrict (Ioc a₀ a₁))) ∧
      Integrable (fun q : Ω × ℝ =>
        if q.2 ≤ X q.1 then φ'' (q.2+t)*(if P q.1 q.2 t then 1 else 0) else 0)
        (ν.prod (volume.restrict (Ioc a₀ a₁))) ∧
      Integrable (fun x => if P x a₀ t then (1:ℝ) else 0) ν) →
    (∫ x, φ (X x+Y x) ∂ν)-(∫ q, φ (X q.1+Y₀ q.2) ∂ν.prod ν) =
      (∫ t in b₀..b₁, Q t)+(∫ t in b₀..b₁, D t) := by
  intro Ω μ ν νᵢ X P Y Y₀ F G U V Q D hA hP hP₀ hmY hmY₀ hPm hPm₀ hφ hbase hY hY₀ hQ hD hU hlocal
  haveI (i : Fin (n+1)) : IsProbabilityMeasure (μ i) :=
    start_one_triple_probability (v i) κ L R hLR hκ (hu i)
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi μ))
  apply integrated_split_comparison_supported ν ν X (fun x => P x (X x)) (fun x => P x a₀)
    b₀ b₁ hb φ φ' hd hP hP₀ hPm hPm₀ hφ hbase hmY hmY₀ hY hY₀ Q D hQ hD
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨hder,hV,hI,hJ,hK,hR,hM,hC⟩ := hlocal t ht
  let p := ∫ y, if P y a₀ t then (1:ℝ) else 0 ∂ν
  let W (s : ℝ) := φ' (s+t)
  let W' (s : ℝ) := φ'' (s+t)
  have hW (a b : ℝ) (h : IntervalIntegrable W' volume a b) :
      (∫ s in a..b, W' s) = W b-W a := by
    unfold W' W
    rw [intervalIntegral.integral_comp_add_right]
    exact hd' _ _ (by simpa [W'] using h.comp_add_right (-t))
  have hw : Measurable W := (hc₁.comp (continuous_id.add continuous_const)).measurable
  have h := actual_split_slice_comparison_integral v κ L R a₀ a₁ t p A G W W' hLR hκ ha hAB (hBO t ht)
    hu hw hW hder hA hU hV hI hJ hK hR hM hC rfl
  have he (x : Ω) (s : ℝ) :
      (if s ≤ X x then G (fun j => startOneTripleBStrict s (x j) t) else 0) =
        (if s ≤ X x ∧ P x s t then (1:ℝ) else 0) := by
    by_cases h₁ : s ≤ X x <;> by_cases h₂ : P x s t <;> simp [h₁,h₂,G,P] at *
  have hp (x : Ω) : W (X x)*G (fun j => startOneTripleBStrict (X x) (x j) t) =
      if P x (X x) t then φ' (X x+t) else 0 := by
    by_cases h : P x (X x) t <;> simp [h,G,P,W] at *
  simp only [X] at he
  simp only [X,W] at hp
  simpa only [he,hp,Q,D,W,W',p,ν,νᵢ,μ] using h

open scoped Classical in
/-- The continuous product split and an independent reference split
have the covariance and mixed-kernel difference of the manuscript.
The reference B path may be taken at the left endpoint by equality
of the strict relative-path marginals. -/
theorem actual_merge_difference {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R a₀ a₁ b₀ b₁ : ℝ)
    (A B : (Fin (n+1) → Fin 3) → Prop) (φ φ' φ'' : ℝ → ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hAB : Ioc a₀ a₁ ⊆ Ioc L R)
    (hBO : ∀ t ∈ Ioc b₀ b₁, Ioc (a₀+t) (a₁+t) ⊆ Ioc L R)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hd' : ∀ z, HasDerivAt φ' (φ'' z) z) :
    let Ω := Fin (n+1) → StartOneTriple
    let μ (i : Fin (n+1)) := startOneTripleMeasure (v i) κ L R
    let ν := Measure.pi μ
    let νᵢ (i : Fin (n+1)) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    let X (x : Ω) := actualStartCutoff A x a₀ a₁
    let P (x : Ω) (s t : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    let Y (x : Ω) := parentClipCutoff (P x (X x)) b₀ b₁
    let Y₀ (y : Ω) := parentClipCutoff (P y a₀) b₀ b₁
    let F (y : Fin (n+1) → Fin 3) : ℝ := if A y then 1 else 0
    let G (y : Fin (n+1) → Fin 3) : ℝ := if B y then 1 else 0
    let U i z := startATestInSlot i F z
    let V i z t := startBTestInSlot i G z t
    let Q (t : ℝ) := ∫ s in a₀..a₁, φ'' (s+t)*
      ((∫ x, if s ≤ X x ∧ P x s t then 1 else 0 ∂ν) -
        (∫ y, if P y a₀ t then 1 else 0 ∂ν)*(∫ x, if s ≤ X x then 1 else 0 ∂ν))
    let D (t : ℝ) := ∑ i, ∫ s in a₀..a₁, ∫ z,
      φ' (s+t)*actualMixedKernelSlot i (v i) κ t A G z s ∂νᵢ i
    (∀ᵐ x ∂ν, Antitone (fun s => A (fun j => startOneTripleAStrict (x j) s))) →
    (∀ x, Antitone (P x (X x))) → (∀ x, Antitone (P x a₀)) →
    MeasurableSet {q : Ω × ℝ | P q.1 (X q.1) q.2} →
    MeasurableSet {q : Ω × ℝ | P q.1 a₀ q.2} →
    (∀ x, IntervalIntegrable (fun t => φ' (X x+t)) volume b₀ b₁) →
    Integrable (fun x => φ (X x+b₀)) ν →
    Integrable (fun q : Ω × ℝ => if q.2 ≤ Y q.1 then φ' (X q.1+q.2) else 0)
      (ν.prod (volume.restrict (Ioc b₀ b₁))) →
    Integrable (fun q : (Ω × Ω) × ℝ => if q.2 ≤ Y₀ q.1.2 then φ' (X q.1.1+q.2) else 0)
      ((ν.prod ν).prod (volume.restrict (Ioc b₀ b₁))) →
    IntervalIntegrable Q volume b₀ b₁ → IntervalIntegrable D volume b₀ b₁ →
    (∀ i z a, Measurable (fun s => U i z s a)) →
    (∀ t ∈ Ioc b₀ b₁,
      IntervalIntegrable (fun s => φ'' (s+t)) volume a₀ a₁ ∧
      (∀ i z a, Measurable (fun s => V i z t s a)) ∧
      (∀ i z, ∀ a c d : Fin 3,
        IntervalIntegrable (fun s => φ' (s+t)*U i z s a*(V i z t s c-V i z t s d)) volume a₀ a₁) ∧
      (∀ i, Integrable (fun q : StartOneTriple × (Fin n → StartOneTriple) =>
        actualSlotJumpObservable i a₀ a₁ t A G (fun s => φ' (s+t)) q.2 q.1)
        ((μ i).prod (νᵢ i))) ∧
      (∀ i, Integrable (fun q : (Fin n → StartOneTriple) × ℝ =>
        φ' (q.2+t)*actualMixedKernelSlot i (v i) κ t A G q.1 q.2)
        ((νᵢ i).prod (volume.restrict (Ioc a₀ a₁)))) ∧
      Integrable (fun q : Ω × ℝ => if q.2 ≤ X q.1 then φ'' (q.2+t) else 0)
        (ν.prod (volume.restrict (Ioc a₀ a₁))) ∧
      Integrable (fun q : Ω × ℝ =>
        if q.2 ≤ X q.1 then φ'' (q.2+t)*(if P q.1 q.2 t then 1 else 0) else 0)
        (ν.prod (volume.restrict (Ioc a₀ a₁))) ∧
      Integrable (fun x => if P x a₀ t then (1:ℝ) else 0) ν) →
    (∫ x, φ (X x+Y x) ∂ν)-(∫ q, φ (X q.1+Y₀ q.2) ∂ν.prod ν) =
      (∫ t in b₀..b₁, Q t)+(∫ t in b₀..b₁, D t) := by
  intro Ω μ ν νᵢ X P Y Y₀ F G U V Q D hA hP hP₀ hPm hPm₀
  exact actual_merge_difference_supported v κ L R a₀ a₁ b₀ b₁ A B φ φ' φ'' hLR hκ ha hb hAB hBO
    hu hd (continuous_iff_continuousAt.mpr fun x => (hd' x).continuousAt)
    (fun a b h => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x) h)
    hA (Filter.Eventually.of_forall hP) (Filter.Eventually.of_forall hP₀)
    (measurable_parent_clip_cutoff _ b₀ b₁ hb hP fun z =>
      (measurable_id.prodMk measurable_const) hPm)
    (measurable_parent_clip_cutoff _ b₀ b₁ hb hP₀ fun z =>
      (measurable_id.prodMk measurable_const) hPm₀) hPm hPm₀

end
end WindowMerge
