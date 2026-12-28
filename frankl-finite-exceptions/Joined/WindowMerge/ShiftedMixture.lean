module

public import Joined.WindowMerge.IndependentRectangle
public import Joined.WindowMerge.ShiftedMerge

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

set_option maxHeartbeats 700000 in
open scoped Classical in
theorem shifted_merge_mixture {I : Type*} [Fintype I] (n : I → ℕ)
    (w : I → ℝ) (hw : (∑ r, w r) = 1)
    (v : (r : I) → Fin (n r+1) → Fin 3 → ℝ) (κ L R a b c d : ℝ)
    (A B : (r : I) → (Fin (n r+1) → Fin 3) → Prop) (φ φ' : ℝ → ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (ha : a ≤ b) (hb : c ≤ d)
    (hAB : Ioc a b ⊆ Ioc L R) (hBO : ∀ t ∈ Ioc c d, Ioc (a+t) (b+t) ⊆ Ioc L R)
    (hu : ∀ r i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v r i) κ L R (e 0) (e 1) (e 2))
    (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hac : ∀ u z, AbsolutelyContinuousOnInterval φ' u z)
    (hA : ∀ r, ∀ x y : Fin (n r+1) → Fin 3,
      (∀ i, x i = y i ∨ v r i (x i) < v r i (y i)) → A r x → A r y)
    (hB : ∀ r, ∀ x y : Fin (n r+1) → Fin 3,
      (∀ i, x i = y i ∨ v r i (x i) < v r i (y i)) → B r x → B r y) :
    let Ω (r : I) := Fin (n r+1) → StartOneTriple
    let μ (r : I) (i : Fin (n r+1)) := startOneTripleMeasure (v r i) κ L R
    let ν (r : I) := Measure.pi (μ r)
    let νᵢ (r : I) (i : Fin (n r+1)) := Measure.pi (fun j : Fin (n r) => μ r (i.succAbove j))
    let X (r : I) (x : Ω r) := actualStartCutoff (A r) x a b
    let P (r : I) (x : Ω r) (s t : ℝ) := B r (fun j => startOneTripleBStrict s (x j) t)
    let Y (r : I) (x : Ω r) := parentClipCutoff (P r x (X r x)) c d
    let Y₀ (r : I) (x : Ω r) := parentClipCutoff (P r x a) c d
    let G (r : I) (y : Fin (n r+1) → Fin 3) : ℝ := if B r y then 1 else 0
    let p (s : ℝ) := ∑ r, w r*(∫ x, if s ≤ X r x then (1:ℝ) else 0 ∂ν r)
    let q (t : ℝ) := ∑ r, w r*(∫ x, if P r x a t then (1:ℝ) else 0 ∂ν r)
    let Q (s t : ℝ) := ∑ r, w r*(∫ x, if s ≤ X r x ∧ P r x s t then (1:ℝ) else 0 ∂ν r)
    let K (s t : ℝ) := ∑ r, w r*(∑ i, ∫ z,
      actualMixedKernelSlot i (v r i) κ t (A r) (G r) z s ∂νᵢ r i)
    (∑ r, w r*(∫ x, φ (X r x+Y r x) ∂ν r)) -
      (∑ r, w r*∑ j, w j*(∫ z, φ (X r z.1+Y₀ j z.2) ∂(ν r).prod (ν j))) =
      (∫ t in c..d, ∫ s in a..b, deriv φ' (s+t)*(Q s t-q t*p s))+
      (∫ t in c..d, ∫ s in a..b, φ' (s+t)*K s t) := by
  intro Ω μ ν νᵢ X P Y Y₀ G p q Q K
  haveI (r : I) (i : Fin (n r+1)) : IsProbabilityMeasure (μ r i) :=
    start_one_triple_probability _ κ L R hLR hκ (hu r i)
  haveI (r : I) : IsProbabilityMeasure (ν r) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (μ r)))
  haveI (r : I) (i : Fin (n r+1)) : IsProbabilityMeasure (νᵢ r i) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun j : Fin (n r) => μ r (i.succAbove j))))
  have hc : Continuous φ' := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (hac (x-1) (x+1)).continuousOn.continuousAt
    rw [uIcc_of_le (by linarith : x-1 ≤ x+1)]
    exact Icc_mem_nhds (by linarith) (by linarith)
  have hcut (r) := actual_clip_pair_measurable (A r) (B r) a b c d ha hb
  have hx (r) : Measurable (X r) := (hcut r).1
  have hp (r) : ∀ᵐ x ∂ν r, Antitone (P r x a) := by
    have hg : ∀ᵐ x ∂ν r, ∀ i : Fin (n r+1),
        ((x i).2.1 = tripleThird → v r i ((x i).1 2) < v r i ((x i).1 1)) := by
      rw [Filter.eventually_all]
      exact fun i => (measurePreserving_eval (μ r) i).quasiMeasurePreserving.ae
        ((start_strict_gap_ae (v r i) κ L R).mono fun _ h => h.2)
    filter_upwards [hg] with x h
    intro t u htu
    exact hB r _ _ fun i => strict_B_antitone _ _ (h i) _ htu
  let p₁ (r : I) (_ s : ℝ) := ∫ x, if s ≤ X r x then (1:ℝ) else 0 ∂ν r
  let q₁ (r : I) (t _ : ℝ) := ∫ x, if P r x a t then (1:ℝ) else 0 ∂ν r
  let Q₁ (r : I) (t s : ℝ) := ∫ x, if s ≤ X r x ∧ P r x s t then (1:ℝ) else 0 ∂ν r
  let J (r : I) (i : Fin (n r+1)) (t s : ℝ) := ∫ z,
    actualMixedKernelSlot i (v r i) κ t (A r) (G r) z s ∂νᵢ r i
  let D (r : I) (t s : ℝ) := ∑ i, J r i t s
  have hp₁ (r) : rectBound a b c d (p₁ r) :=
    rectBound_average (ν r) a b c d (fun _ s x => s ≤ X r x)
      (measurableSet_le measurable_fst.snd ((hx r).comp measurable_snd))
  have hq₁ (r) : rectBound a b c d (q₁ r) :=
    rectBound_average (ν r) a b c d (fun t _ x => P r x a t)
      (actual_B_pass_measurable (B r) _ _ _ measurable_snd measurable_const measurable_fst.fst)
  have hQ₁ (r) : rectBound a b c d (Q₁ r) :=
    ClipBound.average (Icc c d ×ˢ Icc a b) univ (ν r) (Filter.Eventually.of_forall fun _ => mem_univ _)
      (fun p x => if p.2 ≤ X r x ∧ P r x p.2 p.1 then 1 else 0)
      (ClipBound.test _ (fun z : (ℝ × ℝ) × Ω r => z.1.2 ≤ X r z.2 ∧ P r z.2 z.1.2 z.1.1)
      ((measurableSet_le measurable_fst.snd ((hx r).comp measurable_snd)).inter
        (actual_B_pass_measurable (B r) _ _ _ measurable_snd measurable_fst.snd measurable_fst.fst)))
  have hJ (r) (i : Fin (n r+1)) : rectBound a b c d (J r i) :=
    ClipBound.average (Icc c d ×ˢ Icc a b) univ (νᵢ r i)
      (Filter.Eventually.of_forall fun _ => mem_univ _)
      (fun p z => actualMixedKernelSlot i (v r i) κ p.1 (A r) (G r) z p.2)
      (mixed_slot_bound _ _ _ _ _ _ _ _ _ measurable_snd measurable_fst.snd measurable_fst.fst)
  have hD (r) : rectBound a b c d (D r) := by
    simpa only [one_mul,D] using rectBound.sum (J r) (fun _ => 1) (hJ r)
  let T (r j : I) := ∫ z, φ (X r z.1+Y₀ j z.2) ∂(ν r).prod (ν j)
  let S (r : I) := ∫ x, φ (X r x+Y r x) ∂ν r
  let E (r : I) := ∫ x, φ (X r x+c) ∂ν r
  let U (r : I) := ∫ t in c..d, φ' (a+t)*q₁ r t a
  have hT (r j) : T r j = E r+U j+
      mergeRectangle a b c d (deriv φ') (fun t s => q₁ j t s*p₁ r t s) := by
    obtain ⟨hm,hy⟩ := (hcut j).2 (fun _ => a) measurable_const
    exact independent_rectangle (ν r) (ν j) (X r) (fun x => P j x a) a b c d ha hb
      (hx r) (fun _ => parent_clip_cutoff_mem _ _ _ ha) hm (hp j) φ φ' hd hac hy
  have hS (r) : S r-T r r = mergeRectangle a b c d (deriv φ')
      (fun t s => Q₁ r t s-q₁ r t s*p₁ r t s)+mergeRectangle a b c d φ' (D r) := by
    refine (shifted_merge_difference_ac (v r) κ L R a b c d (A r) (B r) φ φ' hLR hκ ha hb
      hAB hBO (hu r) hd hac (hA r) (hB r)).trans ?_
    apply congrArg (fun z => mergeRectangle a b c d (deriv φ')
      (fun t s => Q₁ r t s-q₁ r t s*p₁ r t s)+z)
    have hsum := mergeRectangle_sum ha hb φ' hc.measurable (fun _ _ => hc.intervalIntegrable _ _)
      (J r) (fun _ => 1) (hJ r)
    simp only [one_mul] at hsum
    refine Eq.trans ?_ hsum.symm
    have hi (i) := integrable_translated_clip _ _ _ _ ha hb φ' hc.measurable
      (fun _ _ => hc.intervalIntegrable _ _) (J r i) (hJ r i)
    unfold mergeRectangle
    rw [← intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    simp only [J,integral_const_mul,G,νᵢ,μ]
  have h := rectangle_mixture a b c d ha hb (deriv φ') (measurable_deriv _)
    (fun x y => (hac x y).intervalIntegrable_deriv) w S E U
    (fun r => mergeRectangle a b c d φ' (D r)) T p₁ q₁ Q₁ hw hp₁ hq₁ hQ₁ hT hS
  rw [← mergeRectangle_sum ha hb φ' hc.measurable (fun _ _ => hc.intervalIntegrable _ _) D w hD] at h
  exact h
end
end WindowMerge
