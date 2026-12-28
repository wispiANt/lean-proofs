module

public import Joined.WindowMerge.GainRectangle
public import Joined.WindowMerge.ShiftedKernel
public import Joined.WindowMerge.SlotBilinear

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem shifted_gain_integral {I : Type*} [Fintype I] (n : I → ℕ)
    (w : I → ℝ) (hw : (∑ r, w r) = 1)
    (v : (r : I) → Fin (n r+1) → Fin 3 → ℝ) (κ L R a b c d : ℝ)
    (A B : (r : I) → (Fin (n r+1) → Fin 3) → Prop) (τ h : ℝ)
    (hw₀ : ∀ r, 0 ≤ w r) (hh : 2 < h) (hτ : 0 ≤ τ)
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
    let X (r : I) (x : Ω r) := actualStartCutoff (A r) x a b
    let P (r : I) (x : Ω r) (s t : ℝ) := B r (fun j => startOneTripleBStrict s (x j) t)
    let Y (r : I) (x : Ω r) := parentClipCutoff (P r x (X r x)) c d
    let Y₀ (r : I) (x : Ω r) := parentClipCutoff (P r x a) c d
    let ζ := finitePathMixture w ν
    let U (z : Sigma Ω) := X z.1 z.2
    let V (z : Sigma Ω) := Y₀ z.1 z.2
    let W (z : Sigma Ω) := X z.1 z.2 + Y z.1 z.2
    let mx := ∫ z, U z ∂ζ
    let my := ∫ z, V z ∂ζ
    let sx := (∫ z, |U z-mx|^h ∂ζ)^(1/h)
    let sy := (∫ z, |V z-my|^h ∂ζ)^(1/h)
    let F (r : I) (x : Fin (n r+1) → Fin 3) : ℝ := if A r x then 1 else 0
    let G (r : I) (x : Fin (n r+1) → Fin 3) : ℝ := if B r x then 1 else 0
    let D := (Ioc a b ×ˢ Ioc c d).indicator (fun z =>
      ∑ r, w r*slotBilinear (v r) κ z.1 z.2 (F r) (G r))
    |(∫ z, W z ∂ζ)-mx-my| ≤ 320*κ*τ*(2+4/(h-2))^2*sx*sy ∧
    Measurable D ∧ (∀ z, |D z| ≤ 320*κ*τ*measuredCutoffSpread ζ U z.1*measuredCutoffSpread ζ V z.2) ∧
      (∫ z, W z ∂ζ)-mx-my = ∫ z, D z ∂(volume.prod volume) := by
  intro Ω μ ν X P Y Y₀ ζ U V W mx my sx sy F G D₀
  let νᵢ (r : I) (i : Fin (n r+1)) := Measure.pi (fun j : Fin (n r) => μ r (i.succAbove j))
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
  let J (r : I) (i : Fin (n r+1)) (t s : ℝ) := ∫ z,
    actualMixedKernelSlot i (v r i) κ t (A r) (G r) z s ∂νᵢ r i
  let D (r : I) (t s : ℝ) := ∑ i, J r i t s
  have hJ (r) (i : Fin (n r+1)) : rectBound a b c d (J r i) :=
    ClipBound.average (Icc c d ×ˢ Icc a b) univ (νᵢ r i)
      (Filter.Eventually.of_forall fun _ => mem_univ _)
      (fun p z => actualMixedKernelSlot i (v r i) κ p.1 (A r) (G r) z p.2)
      (mixed_slot_bound _ _ _ _ _ _ _ _ _ measurable_snd measurable_fst.snd measurable_fst.fst)
  have hD (r) : rectBound a b c d (D r) := by
    simpa only [one_mul,D] using rectBound.sum (J r) (fun _ => 1) (hJ r)
  haveI : IsProbabilityMeasure ζ := finite_path_mixture_prob w ν hw₀ hw
  let K (t s : ℝ) := ∑ r, w r*D r t s
  have hU : Measurable U := (measurable_sigma_path_iff _).2 hx
  have hV : Measurable V := (measurable_sigma_path_iff _).2
    (fun r => ((hcut r).2 (fun _ => a) measurable_const).2)
  have hW : Measurable W := (measurable_sigma_path_iff _).2
    (fun r => (hx r).add ((hcut r).2 (X r) (hx r)).2)
  have hX (z) : U z ∈ Icc a b := parent_clip_cutoff_mem _ _ _ ha
  have hY (z) : V z ∈ Icc c d := parent_clip_cutoff_mem _ _ _ hb
  have hZ (z : Sigma Ω) : Y z.1 z.2 ∈ Icc c d := parent_clip_cutoff_mem _ _ _ hb
  have hδ : 0 ≤ 320*κ*τ := by positivity
  unfold D₀
  refine mean_rectangle_data ζ U V hU hV a b c d h (320*κ*τ) _ ha hb hh hδ hX hY K
    (rectBound.sum D w hD) _ ?_ ?_ ?_
  · intro s hs t ht
    refine Finset.sum_congr rfl fun r _ => congrArg (w r * ·) ?_
    exact actual_mixed_slot_matrix (v r) κ L R s t (A r) (G r) (h₀.trans hs.1.le)
      (hs.2.trans h₁) (h₂.trans (add_le_add hs.1.le ht.1.le))
      ((add_le_add hs.2 ht.2).trans h₃) hκ (hu r)
  · intro s hs t ht
    have hVt : measuredCutoffTail ζ V t = ∑ r, w r*(∫ x, G r
        (fun i => startOneTripleBStrict a (x i) t) ∂ν r) := by
      rw [path_mixture_tail w ν hw₀ hw V hV t]
      refine Finset.sum_congr rfl fun r _ => congrArg (w r * ·) ?_
      apply integral_congr_ae
      filter_upwards [hp r] with x hx
      have he : t ≤ V ⟨r,x⟩ ↔ P r x a t := by
        apply strict_read_cutoff_iff (fun i => (x i).2.2-a) _ c d t ht hx
        intro u hu
        have he' (i : Fin (n r+1)) : (x i).2.2 < a+u ↔ (x i).2.2 < a+t := by
          simpa only [sub_lt_iff_lt_add',add_comm] using hu i
        simp only [P,startOneTripleBStrict,he']
      simp only [he]
      rfl
    have hUt := path_mixture_tail w ν hw₀ hw U hU s
    have hpos : 0 ≤ measuredCutoffTail ζ U s*(1-measuredCutoffTail ζ U s) :=
      mul_nonneg measureReal_nonneg (sub_nonneg.mpr (by
        unfold measuredCutoffTail
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ))
    have hK := shifted_mixture_kernel_bounds n w hw hw₀ v κ L R τ a b s t A B h₀ hs
      (hs.2.trans h₁) (h₂.trans (add_le_add_right ht.1.le _))
      ((add_le_add hs.2 ht.2).trans h₃) hκ hτ hv (hclip s hs t ht) hu hA
    unfold measuredCutoffSpread
    rw [mul_assoc,← Real.sqrt_mul hpos,hUt,hVt]
    exact hK.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ)
  · have hAB : Ioc a b ⊆ Ioc L R := fun _ hs => ⟨h₀.trans_lt hs.1,hs.2.trans h₁⟩
    have hBO : ∀ t ∈ Ioc c d, Ioc (a+t) (b+t) ⊆ Ioc L R :=
      fun t ht u hu => ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
    have hlin := shifted_merge_mixture n w hw v κ L R a b c d A B id (fun _ => 1)
      hLR hκ ha hb hAB hBO hu (fun z => hasDerivAt_id z)
      (fun _ _ => (LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval) hA hB
    simp only [id_eq,deriv_const',zero_mul,one_mul,intervalIntegral.integral_zero,zero_add] at hlin
    let T (z : Sigma Ω × Sigma Ω) := U z.1+V z.2
    have hT : ClipBound univ T := ClipBound.continuous_read _ (a+c) (b+d) id continuous_id T
      ((hU.comp measurable_fst).add (hV.comp measurable_snd)) (fun z _ =>
        ⟨add_le_add (hX z.1).1 (hY z.2).1,add_le_add (hX z.1).2 (hY z.2).2⟩)
    have hW' : ClipBound univ W := ClipBound.continuous_read _ (a+c) (b+d) id continuous_id W hW
      (fun z _ => ⟨add_le_add (hX z).1 (hZ z).1,add_le_add (hX z).2 (hZ z).2⟩)
    have hU' : ClipBound univ U := ClipBound.continuous_read _ a b id continuous_id U hU (fun z _ => hX z)
    have hV' : ClipBound univ V := ClipBound.continuous_read _ c d id continuous_id V hV (fun z _ => hY z)
    have hsum : mx+my = ∫ z, T z ∂ζ.prod ζ := by
      unfold T
      rw [integral_add ((hU'.all_integrable ζ).comp_fst (ν := ζ))
        ((hV'.all_integrable ζ).comp_snd (μ := ζ)),integral_fun_fst,integral_fun_snd]
      simp [mx,my] <;> rfl
    rw [sub_sub,hsum,path_mixture_integral w ν hw₀ hw W hW',path_mixture_product w ν hw₀ hw T hT]
    exact hlin

open scoped Classical in
theorem shifted_merge_mean {I : Type*} [Fintype I] (n : I → ℕ)
    (w : I → ℝ) (hw : (∑ r, w r) = 1)
    (v : (r : I) → Fin (n r+1) → Fin 3 → ℝ) (κ L R a b c d : ℝ)
    (A B : (r : I) → (Fin (n r+1) → Fin 3) → Prop) (τ h : ℝ)
    (hw₀ : ∀ r, 0 ≤ w r) (hh : 2 < h) (hτ : 0 ≤ τ)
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
    let X (r : I) (x : Ω r) := actualStartCutoff (A r) x a b
    let P (r : I) (x : Ω r) (s t : ℝ) := B r (fun j => startOneTripleBStrict s (x j) t)
    let Y (r : I) (x : Ω r) := parentClipCutoff (P r x (X r x)) c d
    let Y₀ (r : I) (x : Ω r) := parentClipCutoff (P r x a) c d
    let ζ := finitePathMixture w ν
    let U (z : Sigma Ω) := X z.1 z.2
    let V (z : Sigma Ω) := Y₀ z.1 z.2
    let W (z : Sigma Ω) := X z.1 z.2 + Y z.1 z.2
    let mx := ∫ z, U z ∂ζ
    let my := ∫ z, V z ∂ζ
    let sx := (∫ z, |U z-mx|^h ∂ζ)^(1/h)
    let sy := (∫ z, |V z-my|^h ∂ζ)^(1/h)
    |(∫ z, W z ∂ζ)-mx-my| ≤ 320*κ*τ*(2+4/(h-2))^2*sx*sy := by
  exact (shifted_gain_integral n w hw v κ L R a b c d A B τ h hw₀ hh hτ hv hclip
    hLR hκ ha hb h₀ h₁ h₂ h₃ hu hA hB).1
end
end WindowMerge
