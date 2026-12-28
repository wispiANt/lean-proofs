module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Joined.PriceCorrectedLaw
public import Joined.PriceSectionInput

@[expose] public section

/-! A centered probability on a fixed-dimensional section, obtained from
the feasible branch of Gaussian price duality. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

private theorem price_typed_integral {T X E : Type*} [Fintype T] [MeasurableSpace T]
    [DiscreteMeasurableSpace T] [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (π : PMF T) (ν : Measure X) [SigmaFinite ν]
    (f : T × X → E) (hf : Integrable f (π.toMeasure.prod ν)) :
    (∫ x, f x ∂π.toMeasure.prod ν) = ∫ y, ∑ τ, (π τ).toReal • f (τ,y) ∂ν := by
  rw [integral_prod_symm f hf]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integral_fintype Integrable.of_finite]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),measureReal_def]

private theorem price_density_cap {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (H : ℝ) (h : Ω → ℝ) (hh : ∀ x, h x ≤ H) :
    ν.withDensity (fun x => ENNReal.ofReal (h x)) ≤ ENNReal.ofReal H • ν := by
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hh x))

private theorem price_density_integral {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (P : Measure Ω)
    (w : Ω → ℝ) (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x) (f : Ω → V) :
    (∫ x, f x ∂P.withDensity (fun x => ENNReal.ofReal (w x))) = ∫ x, w x • f x ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw₀ _)]

set_option maxHeartbeats 1400000 in
theorem price_selected_law_dimension (H A η : ℝ) (q : ℕ)
    (hH : 2 ≤ H) (hA : 1 ≤ A) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ n, 4 ≤ n ∧ ∀ {T : Type*} [Fintype T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
      {N : ℕ} (π : PMF T) (a : T → Fin q → ℝ) (E : T → Set (Vec N))
      (ha : ∀ τ j, |a τ j| ≤ A) (hE : ∀ τ, MeasurableSet (E τ))
      (f : Lp ℝ 2 (priceMeasure π N)),
      (∀ᵐ x ∂priceMeasure π N, 0 ≤ f x ∧ f x ≤ H) →
      (∫ x, f x ∂priceMeasure π N) = 1 →
      f =ᵐ[(priceMeasure π N).restrict {x | x.2 ∈ E x.1}ᶜ] 0 →
      (∀ j, 2*η ≤ ∫ x, a x.1 j*f x ∂priceMeasure π N) →
      (∀ k : Fin N, (∫ x, x.2 k*f x ∂priceMeasure π N) = 0) →
      ∃ (g : Fin n → Vec N) (ρ : Measure (T × Vec n)), IsProbabilityMeasure ρ ∧
        (∀ᵐ x ∂ρ, priceSectionValue x.2 g ∈ E x.1) ∧
        ρ.map Prod.snd ≤ ENNReal.ofReal (2*H) • priceSphereLaw n ∧
        (∫ x, x.2 ∂ρ) = 0 ∧
        ∀ j, (7/5)*η ≤ ∫ x, a x.1 j ∂ρ := by
  obtain ⟨n,b,R,c,hn,hb,hR,hc,hSlab,hScale,hcD,hSmall⟩ :=
    price_section_resolution_choice H A η q hH hA hη hη₁
  refine ⟨n,hn,?_⟩
  intro T _ _ _ N π a E ha hE f hf hfM hfE hfScore hfMean
  let γ := stdGaussian (Vec N)
  let Q := priceMeasure π N
  let K : Set (T × Vec N) := {x | x.2 ∈ E x.1}
  have hK : MeasurableSet K := by
    have h : K = ⋃ τ, ({τ} : Set T) ×ˢ E τ := by ext x; simp [K]
    rw [h]
    exact MeasurableSet.iUnion fun τ => (measurableSet_singleton _).prod (hE τ)
  have hH₀ : 0 ≤ H := by linarith
  obtain ⟨w,hw,hwB,hwE,hwf⟩ := price_box_borel Q K hK H hH₀ f hf hfE
  let U (j : Fin q) (x : T × Vec N) := a x.1 j*w x
  let φ := priceTypeAverage π w
  let ψ (j : Fin q) := priceTypeAverage π (U j)
  have hwa (x : T × Vec N) : |w x| ≤ H := by rw [abs_of_nonneg (hwB x).1]; exact (hwB x).2
  have hUs (j : Fin q) : Measurable (U j) :=
    ((Measurable.of_discrete (f := fun t : T => a t j)).comp measurable_fst).mul hw
  have hUa (j : Fin q) (x : T × Vec N) : |U j x| ≤ A*H := by
    rw [show U j x = a x.1 j*w x from rfl,abs_mul]
    exact mul_le_mul (ha _ _) (hwa _) (abs_nonneg _) (by linarith)
  have hφ := priceTypeAverage_measurable π w hw
  have hψ (j : Fin q) := priceTypeAverage_measurable π (U j) (hUs j)
  have hφB (x : Vec N) : 0 ≤ φ x ∧ φ x ≤ H := by
    have hn₀ : 0 ≤ φ x := Finset.sum_nonneg (fun τ _ => mul_nonneg ENNReal.toReal_nonneg (hwB (τ,x)).1)
    exact ⟨hn₀,(le_abs_self _).trans (priceTypeAverage_abs_le π w H hwa x)⟩
  have hψB (j : Fin q) := priceTypeAverage_abs_le π (U j) (A*H) (hUa j)
  have hφM : (∫ x, φ x ∂γ) = 1 := by
    rw [priceTypeAverage_expectation π w hw H hwa,integral_congr_ae hwf,hfM]
  have hψS (j : Fin q) : 2*η ≤ ∫ x, ψ j x ∂γ := by
    rw [priceTypeAverage_expectation π _ (hUs j) _ (hUa j)]
    exact (hfScore j).trans_eq (integral_congr_ae (hwf.mono fun _ h => by simp only [U,h])).symm
  have hφL (y : Vec N) : (∫ x, φ x*⟪y,x⟫ ∂γ) = 0 := by
    let L := innerSL ℝ y
    let F (x : T × Vec N) := w x * L x.2
    have hL : Integrable (fun x : Vec N => L x) γ := L.integrable_comp IsGaussian.integrable_id
    have hi : Integrable F Q := (hL.comp_snd π.toMeasure).bdd_mul hw.aestronglyMeasurable (ae_of_all _ hwa)
    have hφI : (∫ x, φ x*⟪y,x⟫ ∂γ) = ∫ x, F x ∂Q := by
      rw [show Q = π.toMeasure.prod γ from rfl,price_typed_integral π γ F hi]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [φ,priceTypeAverage,F,L,innerSL_apply_apply,smul_eq_mul,Finset.sum_mul,mul_assoc])
    have hiV : Integrable (fun x : T × Vec N => w x • x.2) Q := by
      apply ((IsGaussian.integrable_id (μ := γ)).comp_snd π.toMeasure).norm.const_mul H |>.mono'
        (hw.aestronglyMeasurable.smul (by fun_prop))
      exact ae_of_all _ fun x => by
        change ‖w x • x.2‖ ≤ H * ‖x.2‖
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hwa x) (norm_nonneg _)
    have hV : (∫ x : T × Vec N, w x • x.2 ∂Q) = 0 := by
      ext k
      let L' := EuclideanSpace.proj (𝕜 := ℝ) k
      change L' (∫ x, w x • x.2 ∂Q) = 0
      rw [← L'.integral_comp_comm hiV]
      refine (integral_congr_ae ?_).trans (hfMean k)
      filter_upwards [hwf] with x hx
      change w x*x.2 k = x.2 k*f x
      rw [hx,mul_comm]
    rw [hφI]
    have hEq : F = fun x => L (w x • x.2) := by
      funext x
      change w x*L x.2 = L (w x • x.2)
      rw [map_smul,smul_eq_mul]
    rw [hEq,L.integral_comp_comm hiV,hV,map_zero]
  obtain ⟨g,hM,hS,hm⟩ := price_centered_section_select (n := n) (by omega) φ ψ H A η c
    hH hA hη hc hφ hψ hφB hψB hφM hψS hφL hSmall
  let σ := priceSphereLaw n
  let P := π.toMeasure.prod σ
  let F (x : T × Vec n) := (x.1,priceSectionValue x.2 g)
  have hF : Measurable F := measurable_fst.prodMk
    (priceSection_measurable.comp (measurable_const.prodMk measurable_snd))
  let w' := w ∘ F
  have hw' : Measurable w' := hw.comp hF
  let μ := P.withDensity (fun x => ENNReal.ofReal (w' x))
  have hμ : μ ≤ ENNReal.ofReal H • P := price_density_cap P H w' (fun x => (hwB (F x)).2)
  letI : IsFiniteMeasure (ENNReal.ofReal H • P) := ⟨by
    change ENNReal.ofReal H * P Set.univ < ∞
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  letI : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hμ
  have hCap : μ.map Prod.snd ≤ ENNReal.ofReal H • σ := by
    refine (Measure.map_mono hμ measurable_snd).trans_eq ?_
    rw [Measure.map_smul _ measurable_snd.aemeasurable,measurePreserving_snd.map_eq]
  have hμI (f : T × Vec n → ℝ) := price_density_integral P w' hw' (fun x => (hwB (F x)).1) f
  have hσ_int (f : T × Vec n → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
      Integrable f P := (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)
  have hμM : μ.real Set.univ = priceSectionAverage φ g := by
    rw [← show (∫ _x, (1:ℝ) ∂μ) = μ.real Set.univ by simp,hμI (fun _ => (1:ℝ))]
    simp only [smul_eq_mul,mul_one]
    rw [price_typed_integral π σ w' (hσ_int w' hw' H (fun x => hwa (F x)))]
    rfl
  let s (j : Fin q) (x : T × Vec n) := a x.1 j
  have hsm (j : Fin q) : Measurable (s j) :=
    (Measurable.of_discrete (f := fun t => a t j)).comp measurable_fst
  have hμS (j : Fin q) : (∫ x, s j x ∂μ) = priceSectionAverage (ψ j) g := by
    rw [hμI (s j)]
    have hEq : (fun x => w' x • s j x) = (U j) ∘ F := by
      funext x
      exact mul_comm _ _
    simp only [hEq]
    rw [price_typed_integral π σ _ (hσ_int _ ((hUs j).comp hF) _ (fun x => hUa j (F x)))]
    rfl
  have hμV : (∫ x, x.2 ∂μ) = priceSectionVector φ g := by
    rw [price_density_integral P w' hw' (fun x => (hwB (F x)).1) (Prod.snd : T × Vec n → Vec n)]
    have hI : Integrable (fun x : T × Vec n => w' x • x.2) P := by
      apply (integrable_const H).mono' (hw'.aestronglyMeasurable.smul (by fun_prop))
      have hu := priceSphereLaw_ae_unit (show 0 < n by omega)
      have hu' : ∀ᵐ x : T × Vec n ∂P, ‖x.2‖ = 1 :=
        (measurePreserving_snd (μ := π.toMeasure) (ν := σ)).quasiMeasurePreserving.ae hu
      filter_upwards [hu'] with x hx
      change ‖w' x • x.2‖ ≤ H
      rw [norm_smul,Real.norm_eq_abs,hx,mul_one]
      exact hwa (F x)
    rw [price_typed_integral π σ _ hI]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [φ,priceTypeAverage,w',F,Function.comp_apply,smul_smul,← Finset.sum_smul]
  have hD : 0 < b/Real.sqrt (n:ℝ) := by positivity
  have hDS : Real.sqrt (n:ℝ)*(b/Real.sqrt (n:ℝ)) = b := mul_div_cancel₀ _ (by positivity : 0 < Real.sqrt (n:ℝ)).ne'
  obtain ⟨ρ,hρ,hρμ,hρCap,hρMean,hρS⟩ := price_section_corrected_law μ Prod.snd measurable_snd
    s hsm H A η (b/Real.sqrt (n:ℝ)) c R hH hA hη hη₁ (by omega) hD hR
    (by rwa [hDS]) hScale hcD hCap (fun j x => ha x.1 j)
    (by rwa [hμM]) (fun j => by rw [hμS]; exact hS j) (by rwa [hμV])
  refine ⟨g,ρ,hρ,hρμ.ae_le ?_,hρCap,hρMean,hρS⟩
  have hBad : MeasurableSet (F ⁻¹' Kᶜ) := hF hK.compl
  apply ae_iff.mpr
  change μ (F ⁻¹' Kᶜ) = 0
  rw [withDensity_apply _ hBad]
  trans ∫⁻ x in F ⁻¹' Kᶜ, (0:ℝ≥0∞) ∂P
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hBad] with x hx
    change ENNReal.ofReal (w (F x)) = 0
    rw [hwE (F x) hx,ENNReal.ofReal_zero]
  · simp

end Diffuse
