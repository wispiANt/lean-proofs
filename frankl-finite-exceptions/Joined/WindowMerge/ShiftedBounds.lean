module

public import Joined.WindowMerge.JointSurvival

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem shifted_centered_bounds {I : Type*} [Fintype I] (n : I → ℕ)
    (w : I → ℝ) (hw : (∑ r, w r) = 1)
    (v : (r : I) → Fin (n r+1) → Fin 3 → ℝ) (κ L R a b c d : ℝ)
    (A B : (r : I) → (Fin (n r+1) → Fin 3) → Prop) (τ ρ e mx my : ℝ)
    (hw₀ : ∀ r, 0 ≤ w r) (hρ : 0 ≤ ρ) (he : 0 ≤ e) (hτ : 0 ≤ τ)
    (hv : ∀ r i u, |v r i u| ≤ τ)
    (hclip : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc c d, κ*(|s|+|t|)*(2*τ) ≤ 3/100)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (ha : a ≤ b) (hb : c ≤ d)
    (h₀ : L ≤ a) (h₁ : b ≤ R) (h₂ : L ≤ a+c) (h₃ : b+d ≤ R)
    (hu : ∀ r i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v r i) κ L R (e 0) (e 1) (e 2))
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
    let ζ := finitePathMixture w ν
    let U (z : Sigma Ω) := X z.1 z.2-mx
    let V (z : Sigma Ω) := Y₀ z.1 z.2-my
    let C := centeredRectangle a b c d mx my (fun s t => Q s t-q t*p s)
    let D := centeredRectangle a b c d mx my K
    let A₀ x := measuredCutoffTail ζ V x*(1-measuredCutoffTail ζ V x)
    let B₀ y := measuredCutoffTail ζ U y*(1-measuredCutoffTail ζ U y)
    let k := 320*κ*τ
    let l : ℝ := 17/8
    (∀ s ∈ Ioc a b, ∀ t ∈ Ioc c d,
      |Q s t-p s*q t| ≤ ρ*Real.sqrt ((p s*(1-p s))*(q t*(1-q t)))+e) →
    ∀ x y : ℝ,
      |C (x,y)| ≤ ρ*Real.sqrt (A₀ x)*Real.sqrt (B₀ y)+e ∧
      |C (x,y)| ≤ 2*A₀ x ∧ |C (x,y)| ≤ 2*B₀ y ∧
      |D (x,y)| ≤ k*(A₀ x)^(1-1/l)*(B₀ y)^(1/l) ∧
      |D (x,y)| ≤ k*(A₀ x)^(1/l)*(B₀ y)^(1-1/l) ∧
      |D (x,y)| ≤ k*Real.sqrt (A₀ x)*Real.sqrt (B₀ y) := by
  intro Ω μ ν νᵢ X P Y Y₀ G p q Q K ζ U V C D A₀ B₀ k l hcov x y
  haveI (r : I) (i : Fin (n r+1)) : IsProbabilityMeasure (μ r i) :=
    start_one_triple_probability _ κ L R hLR hκ (hu r i)
  haveI (r : I) : IsProbabilityMeasure (ν r) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (μ r)))
  haveI (r : I) (i : Fin (n r+1)) : IsProbabilityMeasure (νᵢ r i) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun j : Fin (n r) => μ r (i.succAbove j))))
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
  haveI : IsProbabilityMeasure ζ := finite_path_mixture_prob w ν hw₀ hw
  have hk : 0 ≤ k := by unfold k; positivity
  have hA₀ : 0 ≤ A₀ x := spread_pos ζ V x
  have hB₀ : 0 ≤ B₀ y := spread_pos ζ U y
  by_cases h : x+my ∈ Ioc c d ∧ y+mx ∈ Ioc a b
  · let t := x+my
    let s := y+mx
    have ht : t ∈ Ioc c d := h.1
    have hs : s ∈ Ioc a b := h.2
    let U₀ (z : Sigma Ω) := X z.1 z.2
    let V₀ (z : Sigma Ω) := Y₀ z.1 z.2
    have hU : Measurable U₀ := (measurable_sigma_path_iff _).2 hx
    have hV : Measurable V₀ := (measurable_sigma_path_iff _).2
      (fun r => ((hcut r).2 (fun _ => a) measurable_const).2)
    have hVt : measuredCutoffTail ζ V₀ t = q t := by
      rw [path_mixture_tail w ν hw₀ hw V₀ hV t]
      refine Finset.sum_congr rfl fun r _ => congrArg (w r * ·) ?_
      apply integral_congr_ae
      filter_upwards [hp r] with x hx
      have he : t ≤ V₀ ⟨r,x⟩ ↔ P r x a t := by
        apply strict_read_cutoff_iff (fun i => (x i).2.2-a) _ c d t ht hx
        intro u hu
        have he' (i : Fin (n r+1)) : (x i).2.2 < a+u ↔ (x i).2.2 < a+t := by
          simpa only [sub_lt_iff_lt_add',add_comm] using hu i
        simp only [P,startOneTripleBStrict,he']
      simp only [he]
    have hUt : measuredCutoffTail ζ U₀ s = p s := path_mixture_tail w ν hw₀ hw U₀ hU s
    have hAx : A₀ x = q t*(1-q t) := by
      have h := (centered_tail_add ζ V₀ my x).trans hVt
      exact congrArg (fun z => z*(1-z)) h
    have hBy : B₀ y = p s*(1-p s) := by
      have h := (centered_tail_add ζ U₀ mx y).trans hUt
      exact congrArg (fun z => z*(1-z)) h
    let S := {z : Sigma Ω | s ≤ U₀ z}
    let T := {z : Sigma Ω | P z.1 z.2 s t}
    have hmS : MeasurableSet S := measurableSet_le measurable_const hU
    have hmT : MeasurableSet T := by
      change MeasurableSet[⨅ i, MeasurableSpace.map (Sigma.mk i) inferInstance] T
      rw [MeasurableSpace.measurableSet_iInf]
      intro r
      exact actual_B_pass_measurable (B r) _ _ _ measurable_id measurable_const measurable_const
    have htq : q t = ζ.real T := by
      refine Eq.trans ?_ (mixture_event w ν hw₀ hw (fun z => P z.1 z.2 s t) hmT)
      refine Finset.sum_congr rfl fun r _ => congrArg (w r * ·) ?_
      exact strict_B_relative_mean_eq _ (v r) (G r) κ L R a s t hκ (hu r) h₀ hs.1.le
        (hs.2.trans h₁) (by linarith [ht.1]) (by linarith [ht.2,hs.2])
    have htQ : Q s t = ζ.real (S ∩ T) :=
      mixture_event w ν hw₀ hw (fun z => s ≤ U₀ z ∧ P z.1 z.2 s t) (hmS.inter hmT)
    have htp : p s = ζ.real S := hUt.symm
    have hj := joint_survival_bounds ζ S T hmT
    dsimp only at hj
    rw [← htQ,← htp,← htq,← hAx,← hBy] at hj
    have hK : |K s t| ≤ k*min (Real.sqrt (B₀ y*A₀ x))
        (min ((B₀ y)^(9/17:ℝ)*(A₀ x)^(8/17:ℝ)) ((B₀ y)^(8/17:ℝ)*(A₀ x)^(9/17:ℝ))) := by
      rw [hAx,hBy]
      exact shifted_mixture_kernel_bounds n w hw hw₀ v κ L R τ a b s t A B h₀ hs
        (hs.2.trans h₁) (h₂.trans (add_le_add_right ht.1.le _))
        ((add_le_add hs.2 ht.2).trans h₃) hκ hτ hv (hclip s hs t ht) hu hA
    have hc := hcov s hs t ht
    rw [mul_comm (p s) (q t),← hAx,← hBy,mul_comm (B₀ y),Real.sqrt_mul hA₀,← mul_assoc] at hc
    simp only [C,D,centeredRectangle,ite_eq_left h]
    refine ⟨hc,hj.2.trans (by linarith),hj.1.trans (by linarith),?_⟩
    rw [mul_min_of_nonneg _ _ hk,mul_min_of_nonneg _ _ hk,Real.sqrt_mul hB₀] at hK
    obtain ⟨h₁,h₂,h₃⟩ := And.intro (le_min_iff.mp hK).1 (le_min_iff.mp (le_min_iff.mp hK).2)
    rw [show 1-1/l = 9/17 by unfold l; norm_num,show 1/l = 8/17 by unfold l; norm_num]
    rw [mul_assoc,mul_comm ((A₀ x)^(9/17:ℝ)),mul_assoc k,mul_comm ((A₀ x)^(8/17:ℝ)),
      mul_assoc k,mul_comm (Real.sqrt (A₀ x))]
    exact ⟨h₃,h₂,h₁⟩
  simp only [C,D,centeredRectangle,ite_eq_right h,abs_zero]
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity,by positivity⟩
end
end WindowMerge
