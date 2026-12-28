module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Joined.WindowMerge.CenteredRectangle
public import Joined.WindowMerge.ShiftedMean
public import Joined.WindowMerge.SplitPowerTest

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem shifted_centered_comparison {I : Type*} [Fintype I] (n : I → ℕ)
    (w : I → ℝ) (hw : (∑ r, w r) = 1)
    (v : (r : I) → Fin (n r+1) → Fin 3 → ℝ) (κ L R a b c d : ℝ)
    (A B : (r : I) → (Fin (n r+1) → Fin 3) → Prop) (H mx my : ℝ)
    (hw₀ : ∀ r, 0 ≤ w r) (ha₀ : -H+mx ≤ a) (hb₀ : b ≤ H+mx)
    (hc₀ : -H+my ≤ c) (hd₀ : d ≤ H+my)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (ha : a ≤ b) (hb : c ≤ d)
    (hAB : Ioc a b ⊆ Ioc L R) (hBO : ∀ t ∈ Ioc c d, Ioc (a+t) (b+t) ⊆ Ioc L R)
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
    let W (z : Sigma Ω) := X z.1 z.2+Y z.1 z.2
    let C := centeredRectangle a b c d mx my (fun s t => Q s t-q t*p s)
    let D := centeredRectangle a b c d mx my K
    Measurable C ∧ Measurable D ∧
    (∫ z, W z ∂ζ)-(∫ z, U z ∂ζ)-(∫ z, V z ∂ζ)-(mx+my) =
      (∫ x in (-H)..H, ∫ y in (-H)..H, D (x,y)) ∧
    ∀ u : ℝ, 2 ≤ u →
      (∫ z, |W z-(mx+my)|^u ∂ζ)-(∫ z, |V z.1+U z.2|^u ∂ζ.prod ζ) =
        (∫ x in (-H)..H, ∫ y in (-H)..H, u*(u-1)*|x+y|^(u-2)*C (x,y))+
        (∫ x in (-H)..H, ∫ y in (-H)..H, u*(x+y)*|x+y|^(u-2)*D (x,y)) := by
  intro Ω μ ν νᵢ X P Y Y₀ G p q Q K ζ U V W C D
  haveI (r : I) (i : Fin (n r+1)) : IsProbabilityMeasure (μ r i) :=
    start_one_triple_probability _ κ L R hLR hκ (hu r i)
  haveI (r : I) : IsProbabilityMeasure (ν r) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (μ r)))
  haveI (r : I) (i : Fin (n r+1)) : IsProbabilityMeasure (νᵢ r i) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun j : Fin (n r) => μ r (i.succAbove j))))
  have hcut (r) := actual_clip_pair_measurable (A r) (B r) a b c d ha hb
  have hx (r) : Measurable (X r) := (hcut r).1
  let p₁ (r : I) (_ s : ℝ) := ∫ x, if s ≤ X r x then (1:ℝ) else 0 ∂ν r
  let q₁ (r : I) (t _ : ℝ) := ∫ x, if P r x a t then (1:ℝ) else 0 ∂ν r
  let Q₁ (r : I) (t s : ℝ) := ∫ x, if s ≤ X r x ∧ P r x s t then (1:ℝ) else 0 ∂ν r
  let J (r : I) (i : Fin (n r+1)) (t s : ℝ) := ∫ z,
    actualMixedKernelSlot i (v r i) κ t (A r) (G r) z s ∂νᵢ r i
  let D₁ (r : I) (t s : ℝ) := ∑ i, J r i t s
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
  have hD (r) : rectBound a b c d (D₁ r) := by
    simpa only [one_mul,D₁] using rectBound.sum (J r) (fun _ => 1) (hJ r)
  haveI : IsProbabilityMeasure ζ := finite_path_mixture_prob w ν hw₀ hw
  refine ⟨centered_rectangle_measurable a b c d mx my _
    ((rectBound.sum Q₁ w hQ₁).sub ((rectBound.sum q₁ w hq₁).mul (rectBound.sum p₁ w hp₁))),
    centered_rectangle_measurable a b c d mx my K (rectBound.sum D₁ w hD),?_⟩
  let U₀ (z : Sigma Ω) := X z.1 z.2
  let V₀ (z : Sigma Ω) := Y₀ z.1 z.2
  have hU : Measurable U₀ := (measurable_sigma_path_iff _).2 hx
  have hV : Measurable V₀ := (measurable_sigma_path_iff _).2
    (fun r => ((hcut r).2 (fun _ => a) measurable_const).2)
  have hW : Measurable W := (measurable_sigma_path_iff _).2
    (fun r => (hx r).add ((hcut r).2 (X r) (hx r)).2)
  have hX (z) : U₀ z ∈ Icc a b := parent_clip_cutoff_mem _ _ _ ha
  have hY (z) : V₀ z ∈ Icc c d := parent_clip_cutoff_mem _ _ _ hb
  have hZ (z : Sigma Ω) : Y z.1 z.2 ∈ Icc c d := parent_clip_cutoff_mem _ _ _ hb
  let T (z : Sigma Ω × Sigma Ω) := U₀ z.1+V₀ z.2
  have he (φ φ' : ℝ → ℝ) (hd : ∀ z, HasDerivAt φ (φ' z) z)
      (hac : ∀ u z, AbsolutelyContinuousOnInterval φ' u z) :
      (∫ z, φ (W z) ∂ζ)-(∫ z, φ (T z) ∂ζ.prod ζ) =
        (∫ t in c..d, ∫ s in a..b, deriv φ' (s+t)*(Q s t-q t*p s))+
        (∫ t in c..d, ∫ s in a..b, φ' (s+t)*K s t) := by
    have hφ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    have hT := ClipBound.continuous_read univ (a+c) (b+d) φ hφ T
      ((hU.comp measurable_fst).add (hV.comp measurable_snd)) (fun z _ =>
        ⟨add_le_add (hX z.1).1 (hY z.2).1,add_le_add (hX z.1).2 (hY z.2).2⟩)
    have hW' := ClipBound.continuous_read univ (a+c) (b+d) φ hφ W hW
      (fun z _ => ⟨add_le_add (hX z).1 (hZ z).1,add_le_add (hX z).2 (hZ z).2⟩)
    rw [path_mixture_integral w ν hw₀ hw _ hW',path_mixture_product w ν hw₀ hw _ hT]
    exact shifted_merge_mixture n w hw v κ L R a b c d A B φ φ' hLR hκ ha hb
      hAB hBO hu hd hac hA hB
  have hrect := centered_rectangle_integral a b c d mx my H ha₀ ha hb₀ hc₀ hb hd₀
  constructor
  · have hlin := he id (fun _ => 1) (fun z => hasDerivAt_id z)
      (fun _ _ => (LipschitzWith.const (1:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval)
    simp only [id_eq,deriv_const',zero_mul,one_mul,intervalIntegral.integral_zero,zero_add] at hlin
    have hD' := hrect K (fun _ => 1)
    simp only [one_mul] at hD'
    have hU' : ClipBound univ U₀ := ClipBound.continuous_read _ a b id continuous_id U₀ hU (fun z _ => hX z)
    have hV' : ClipBound univ V₀ := ClipBound.continuous_read _ c d id continuous_id V₀ hV (fun z _ => hY z)
    have hi := hU'.all_integrable ζ
    have hj := hV'.all_integrable ζ
    have hsum : (∫ z, T z ∂ζ.prod ζ) = (∫ z, U z ∂ζ)+(∫ z, V z ∂ζ)+(mx+my) := by
      change (∫ z, U₀ z.1+V₀ z.2 ∂ζ.prod ζ) =
        (∫ z, U₀ z-mx ∂ζ)+(∫ z, V₀ z-my ∂ζ)+(mx+my)
      rw [integral_add (hi.comp_fst ζ) (hj.comp_snd ζ),integral_fun_fst,integral_fun_snd,
        integral_sub hi (integrable_const _),integral_sub hj (integrable_const _)]
      simp only [integral_const,probReal_univ,one_smul]
      ring
    rw [hsum] at hlin
    refine Eq.trans ?_ (hlin.trans hD'.symm)
    ring
  intro u hu
  let φ (z : ℝ) := |z-(mx+my)|^u
  let f (z : ℝ) := u*z*|z|^(u-2)
  let g (z : ℝ) := u*(u-1)*|z|^(u-2)
  let φ' (z : ℝ) := f (z-(mx+my))
  have hder (z) : HasDerivAt φ' (g (z-(mx+my))) z :=
    (split_centered_power_derivatives u (mx+my) z hu).2
  have hd : deriv φ' = fun z => g (z-(mx+my)) := funext fun z => (hder z).deriv
  have hcd : ContDiff ℝ 1 φ' := by
    rw [contDiff_one_iff_deriv,hd]
    exact ⟨fun z => (hder z).differentiableAt,continuous_const.mul
      ((Real.continuous_rpow_const (sub_nonneg.mpr hu)).comp (continuous_id.sub continuous_const).abs)⟩
  have hpow := he φ φ' (fun z => (split_centered_power_derivatives u (mx+my) z hu).1)
    (fun _ _ => hcd.contDiffOn.absolutelyContinuousOnInterval)
  rw [hd,← hrect (fun s t => Q s t-q t*p s) g] at hpow
  have hi : (∫ z, |V z.1+U z.2|^u ∂ζ.prod ζ) = ∫ z, φ (T z) ∂ζ.prod ζ := by
    rw [← integral_prod_swap (μ := ζ) (ν := ζ) (fun z => φ (T z))]
    apply integral_congr_ae
    filter_upwards with z
    change |(V₀ z.1-my)+(U₀ z.2-mx)|^u = |U₀ z.2+V₀ z.1-(mx+my)|^u
    rw [show (V₀ z.1-my)+(U₀ z.2-mx) = U₀ z.2+V₀ z.1-(mx+my) by ring]
  rw [hi]
  exact hpow.trans (congrArg (_ + ·) (hrect K f).symm)
end
end WindowMerge
