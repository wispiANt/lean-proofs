module

public import Joined.WindowMerge.ShiftedBounds
public import Joined.WindowMerge.SplitCap

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

theorem centered_child_properties {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (a b H : ℝ) (hH : b-a ≤ H) (hx : ∀ x, X x ∈ Icc a b) :
    let m := ∫ z, X z ∂μ
    let U z := X z-m
    (-H+m) ≤ a ∧ b ≤ H+m ∧ (∀ z, |U z| ≤ H) ∧ Measurable U ∧
    Integrable U μ ∧ Integrable (fun x => (U x)^2) μ ∧ (∫ z, U z ∂μ) = 0 := by
  intro m U
  have hi : Integrable X μ :=
    (ClipBound.continuous_read univ a b id continuous_id X hX (fun x _ => hx x)).all_integrable μ
  have hl : a ≤ m := by simpa using integral_mono (integrable_const a) hi (fun z => (hx z).1)
  have hr : m ≤ b := by simpa using integral_mono hi (integrable_const b) (fun z => (hx z).2)
  have hu (z) : |U z| ≤ H := by
    unfold U
    rw [abs_le]
    constructor <;> linarith [(hx z).1,(hx z).2]
  have hm := hX.sub_const m
  refine ⟨by linarith,by linarith,hu,hm,hi.sub (integrable_const m),?_,?_⟩
  · exact (ClipBound.continuous_read univ (-H) H (fun x => x^2) (by fun_prop) U hm
      (fun z _ => abs_le.mp (hu z))).all_integrable μ
  · unfold U
    rw [integral_sub hi (integrable_const m),integral_const,probReal_univ,one_smul]
    exact sub_self m

set_option maxHeartbeats 2200000 in
open scoped Classical in
theorem shifted_merge_moments {I : Type*} [Fintype I] (n : I → ℕ)
    (w : I → ℝ) (hw : (∑ r, w r) = 1)
    (v : (r : I) → Fin (n r+1) → Fin 3 → ℝ) (κ L R a b c d : ℝ)
    (A B : (r : I) → (Fin (n r+1) → Fin 3) → Prop) (τ ρ e H h : ℝ)
    (hH : 0 < H) (hXH : b-a ≤ H) (hYH : d-c ≤ H) (hh : 2 < h) (hhp : h < 17/8)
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
    let X (r : I) (x : Ω r) := actualStartCutoff (A r) x a b
    let P (r : I) (x : Ω r) (s t : ℝ) := B r (fun j => startOneTripleBStrict s (x j) t)
    let Y (r : I) (x : Ω r) := parentClipCutoff (P r x (X r x)) c d
    let Y₀ (r : I) (x : Ω r) := parentClipCutoff (P r x a) c d
    let p (s : ℝ) := ∑ r, w r*(∫ x, if s ≤ X r x then (1:ℝ) else 0 ∂ν r)
    let q (t : ℝ) := ∑ r, w r*(∫ x, if P r x a t then (1:ℝ) else 0 ∂ν r)
    let Q (s t : ℝ) := ∑ r, w r*(∫ x, if s ≤ X r x ∧ P r x s t then (1:ℝ) else 0 ∂ν r)
    let ζ := finitePathMixture w ν
    let U₀ (z : Sigma Ω) := X z.1 z.2
    let V₀ (z : Sigma Ω) := Y₀ z.1 z.2
    let mx := ∫ z, U₀ z ∂ζ
    let my := ∫ z, V₀ z ∂ζ
    let U (z : Sigma Ω) := U₀ z-mx
    let V (z : Sigma Ω) := V₀ z-my
    let W (z : Sigma Ω) := X z.1 z.2+Y z.1 z.2
    let m := ∫ z, W z ∂ζ
    let A₁ := ∫ z, |V z|^h ∂ζ
    let A₂ := ∫ z, |U z|^h ∂ζ
    let T := A₁^(2/h)+A₂^(2/h)
    let Z := (∫ z, (V z)^2 ∂ζ)+(∫ z, (U z)^2 ∂ζ)
    let k := 320*κ*τ
    let l : ℝ := 17/8
    let coeff (u : ℝ) := 16*(u-1)*Real.sqrt (2*ρ)+8*k*(H/(u^(1/l)*(1-(u-1)/(l-1))^(1-1/l)))
    let loss (u : ℝ) := 4*u*(u-1)*(2*H)^(u-2)*e*H^2
    let η := k*(2+4/(h-2))^2*H
    (∀ s ∈ Ioc a b, ∀ t ∈ Ioc c d,
      |Q s t-p s*q t| ≤ ρ*Real.sqrt ((p s*(1-p s))*(q t*(1-q t)))+e) →
    |m-(mx+my)| ≤ k*(2+4/(h-2))^2*A₂^(1/h)*A₁^(1/h) ∧
    (∫ z, (W z-m)^2 ∂ζ) ≤ (1+coeff 2)*Z+loss 2 ∧
    (∫ z, |W z-m|^h ∂ζ)^(2/h) ≤
      (1+η)*(1+coeff h+η)*T+(1+η)*24^(2/h)*Z+(1+η)*(loss h)^(2/h) := by
  intro Ω μ ν X P Y Y₀ p q Q ζ U₀ V₀ mx my U V W m A₁ A₂ T Z k l coeff loss η hcov
  haveI (r : I) (i : Fin (n r+1)) : IsProbabilityMeasure (μ r i) :=
    start_one_triple_probability _ κ L R hLR hκ (hu r i)
  haveI (r : I) : IsProbabilityMeasure (ν r) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (μ r)))
  have hcut (r) := actual_clip_pair_measurable (A r) (B r) a b c d ha hb
  have hx (r) : Measurable (X r) := (hcut r).1
  haveI : IsProbabilityMeasure ζ := finite_path_mixture_prob w ν hw₀ hw
  have hU : Measurable U₀ := (measurable_sigma_path_iff _).2 hx
  have hV : Measurable V₀ := (measurable_sigma_path_iff _).2
    (fun r => ((hcut r).2 (fun _ => a) measurable_const).2)
  have hW : Measurable W := (measurable_sigma_path_iff _).2
    (fun r => (hx r).add ((hcut r).2 (X r) (hx r)).2)
  have hX (z) : U₀ z ∈ Icc a b := parent_clip_cutoff_mem _ _ _ ha
  have hY (z) : V₀ z ∈ Icc c d := parent_clip_cutoff_mem _ _ _ hb
  have hZ (z : Sigma Ω) : Y z.1 z.2 ∈ Icc c d := parent_clip_cutoff_mem _ _ _ hb
  obtain ⟨hax,hbx,hBU,hUm,hiU,hiU₂,hcU⟩ := centered_child_properties ζ U₀ hU a b H hXH hX
  obtain ⟨hcy,hdy,hBV,hVm,hiV,hiV₂,hcV⟩ := centered_child_properties ζ V₀ hV c d H hYH hY
  have hAB : Ioc a b ⊆ Ioc L R := fun _ hs => ⟨h₀.trans_lt hs.1,hs.2.trans h₁⟩
  have hBO : ∀ t ∈ Ioc c d, Ioc (a+t) (b+t) ⊆ Ioc L R :=
    fun t ht u hu => ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
  have hmean : |m-(mx+my)| ≤ k*(2+4/(h-2))^2*A₂^(1/h)*A₁^(1/h) := by
    rw [← sub_sub]
    exact shifted_merge_mean n w hw v κ L R a b c d A B τ h hw₀ hh hτ hv hclip hLR
      hκ ha hb h₀ h₁ h₂ h₃ hu hA hB
  obtain ⟨hmC,hmD,_,hp⟩ := shifted_centered_comparison n w hw v κ L R a b c d A B H mx my
    hw₀ hax hbx hcy hdy hLR hκ ha hb hAB hBO hu hA hB
  have hbd := shifted_centered_bounds n w hw v κ L R a b c d A B τ ρ e mx my hw₀ hρ he
    hτ hv hclip hLR hκ ha hb h₀ h₁ h₂ h₃ hu hA hB hcov
  have hk : 0 ≤ k := by unfold k; positivity
  have hraw (u : ℝ) (hu₂ : 2 ≤ u) (hul : u < l) :
      (∫ z, |W z-(mx+my)|^u ∂ζ) ≤ (∫ z, |V z.1+U z.2|^u ∂ζ.prod ζ)+
        coeff u*((∫ z, |V z|^u ∂ζ)+(∫ z, |U z|^u ∂ζ))+loss u := by
    have hu₃ : u ≤ 3 := by unfold l at hul; linarith
    have hr := measured_raw_split_error ζ ζ V U hVm hUm _ _ 0 0 H u l ρ e k
      hH hu₂ hu₃ hul hρ he hk
      (Filter.Eventually.of_forall fun x => by simpa only [zero_sub,zero_add,mem_Icc] using abs_le.mp (hBV x))
      (Filter.Eventually.of_forall fun x => by simpa only [zero_sub,zero_add,mem_Icc] using abs_le.mp (hBU x))
      hmC hmD (by
        intro x _ y _
        obtain ⟨r₁,r₂,r₃,r₄,r₅,_⟩ := hbd x y
        exact ⟨r₁,r₂,r₃,r₄,r₅⟩)
    simp only [zero_sub, zero_add, sub_zero] at hr
    rw [add_assoc,← sub_le_iff_le_add']
    exact (hp u hu₂).le.trans (abs_le.mp hr).2
  have hclip (z) : W z ∈ Icc (a+c) (b+d) :=
    ⟨add_le_add (hX z).1 (hZ z).1,add_le_add (hX z).2 (hZ z).2⟩
  have hiW : Integrable W ζ :=
    (ClipBound.continuous_read univ _ _ id continuous_id W hW (fun z _ => hclip z)).all_integrable ζ
  have hiW₂ : Integrable (fun z => (W z)^2) ζ :=
    (ClipBound.continuous_read univ _ _ (fun z => z^2) (by fun_prop) W hW
      (fun z _ => hclip z)).all_integrable ζ
  refine ⟨hmean,?_,?_⟩
  · apply measured_split_variance_from_raw ζ ζ ζ W V U (mx+my) (coeff 2) (loss 2)
      hiW hiW₂ hiV hiU hiV₂ hiU₂ hcV hcU
    simpa only [Real.rpow_two,sq_abs] using hraw 2 le_rfl (by unfold l; norm_num)
  have hη : 0 ≤ η := by unfold η; positivity
  have hh₁ : 0 ≤ h-1 := by linarith
  have hh₀ : 0 ≤ h := by linarith
  have hloss : 0 ≤ loss h := by unfold loss; positivity
  have hcoeff : 0 ≤ coeff h := by
    have hr : 0 ≤ 1-(h-1)/(l-1) := by
      unfold l
      exact sub_nonneg.mpr ((div_le_one (by norm_num : (0:ℝ) < 17/8-1)).2 (by linarith))
    unfold coeff
    positivity
  refine measured_centered_split_power ζ ζ ζ W V U hW hVm hUm H H h (mx+my)
    (coeff h) η (loss h) hh.le (by linarith) hcoeff hη hloss hBV hBU (hraw h hh.le hhp) ?_
  have hA₁ : 0 ≤ A₁ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hA₂ : 0 ≤ A₂ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hs : A₁^(1/h) ≤ Real.sqrt T := by
    apply Real.le_sqrt_of_sq_le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA₁, show 1/h*(2:ℕ)=2/h by push_cast; ring]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hA₂ _)
  have hη' : k*(2+4/(h-2))^2*A₂^(1/h) ≤ η :=
    mul_le_mul_of_nonneg_left (child_power_clip ζ U hUm H h hH hh hBU).2 (by positivity)
  exact hmean.trans (mul_le_mul hη' hs (Real.rpow_nonneg hA₁ _) hη)
end
end WindowMerge
