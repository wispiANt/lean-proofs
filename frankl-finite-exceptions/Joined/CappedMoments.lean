module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.L2Space
public import Joined.MomentCompactness

@[expose] public section

/-! The capped moment image in the duality step of the price theorem. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace Diffuse

variable {Ω : Type*} [MeasurableSpace Ω]

private def integralL2 (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s) :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ))

private theorem integralL2_apply (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω)
    (hs : MeasurableSet s) (h : Lp ℝ 2 μ) : integralL2 μ s hs h = ∫ x in s, h x ∂μ := by
  unfold integralL2
  rw [innerSL_apply_apply, L2.inner_indicatorConstLp_one]

private def boxCarrier (μ : Measure Ω) [IsFiniteMeasure μ] (H : ℝ) : Set (Lp ℝ 2 μ) :=
  ⋂ (s : Set Ω) (hs : MeasurableSet s), (integralL2 μ s hs) ⁻¹' Icc 0 (H * μ.real s)

private theorem boxCarrier_iff (μ : Measure Ω) [IsFiniteMeasure μ] (H : ℝ) (h : Lp ℝ 2 μ) :
    h ∈ boxCarrier μ H ↔ ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H := by
  have hint : Integrable h μ := integrableOn_univ.1
    (integrableOn_Lp_of_measure_ne_top h (by norm_num) (measure_ne_top μ univ))
  simp only [boxCarrier, mem_iInter, mem_preimage, integralL2_apply]
  constructor
  · intro hbounds
    have hpos : 0 ≤ᵐ[μ] h :=
      ae_nonneg_of_forall_setIntegral_nonneg hint (fun s hs _ => (hbounds s hs).1)
    have hcap : h ≤ᵐ[μ] (fun _ => H) := ae_le_of_forall_setIntegral_le hint (integrable_const H)
      (fun s hs _ => by simpa [setIntegral_const, smul_eq_mul, mul_comm] using (hbounds s hs).2)
    exact hpos.and hcap
  · intro hb s hs
    have hsr := ae_restrict_of_ae (s := s) hb
    refine ⟨integral_nonneg_of_ae (hsr.mono fun _ hx => hx.1), ?_⟩
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using
      (integral_mono_ae hint.integrableOn (integrable_const H) (hsr.mono fun _ hx => hx.2))

private theorem boxCarrier_closed (μ : Measure Ω) [IsFiniteMeasure μ] (H : ℝ) :
    IsClosed (boxCarrier μ H) :=
  isClosed_iInter (fun s => isClosed_iInter (fun hs =>
    isClosed_Icc.preimage (integralL2 μ s hs).continuous))

private theorem boxCarrier_convex (μ : Measure Ω) [IsFiniteMeasure μ] (H : ℝ) :
    Convex ℝ (boxCarrier μ H) :=
  convex_iInter (fun s => convex_iInter (fun hs =>
    (convex_Icc _ _).linear_preimage (integralL2 μ s hs).toLinearMap))

private theorem Lp_norm_le_of_box (μ : Measure Ω) [IsProbabilityMeasure μ] (H : ℝ)
    (hH : 0 ≤ H) {h : Lp ℝ 2 μ} (hh : ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H) : ‖h‖ ≤ H := by
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (f := h) hH
    (hh.mono fun x hx => by simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)

private theorem hilbert_convex_compact_moment_image
    {L F : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (T : L →L[ℝ] F) (K : Set L) (hK : IsClosed K) (hc : Convex ℝ K)
    (R : ℝ) (hb : ∀ x ∈ K, ‖x‖ ≤ R) :
    Convex ℝ (T '' K) ∧ IsCompact (T '' K) := by
  refine ⟨hc.linear_image T.toLinearMap, Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hilbert_closed_convex_image T K hK hc R hb, ?_⟩⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨‖T‖ * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _))

/-- The image of the pointwise unit box under a finite moment map is compact. -/
theorem unit_box_moment_image (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (T : Lp ℝ 2 μ →L[ℝ] F) :
    Convex ℝ (T '' {h | ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1}) ∧
      IsCompact (T '' {h | ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1}) := by
  have he : {h : Lp ℝ 2 μ | ∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ 1} = boxCarrier μ 1 :=
    Set.ext fun h => (boxCarrier_iff μ 1 h).symm
  rw [he]
  exact hilbert_convex_compact_moment_image T _ (boxCarrier_closed μ 1)
    (boxCarrier_convex μ 1) ((measureUnivNNReal μ : ℝ)^((2:ℝ≥0∞).toReal⁻¹)*1)
    (fun x hx => Lp.norm_le_of_ae_bound (f := x) zero_le_one
      (((boxCarrier_iff μ 1 _).mp hx).mono fun _ h => by
        rw [Real.norm_of_nonneg h.1]
        exact h.2))

private def capCarrier (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (H : ℝ) : Set (Lp ℝ 2 μ) :=
  boxCarrier μ H ∩
  ((integralL2 μ univ MeasurableSet.univ) ⁻¹' {1} ∩
    (integralL2 μ Eᶜ hE.compl) ⁻¹' {0})

private theorem capCarrier_iff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (H : ℝ) (h : Lp ℝ 2 μ) :
    h ∈ capCarrier μ E hE H ↔
      (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H) ∧
      (∫ x, h x ∂μ) = 1 ∧ h =ᵐ[μ.restrict Eᶜ] 0 := by
  have hint : Integrable h μ := integrableOn_univ.1
    (integrableOn_Lp_of_measure_ne_top h (by norm_num) (measure_ne_top μ univ))
  simp only [capCarrier, mem_inter_iff, boxCarrier_iff, mem_preimage, mem_singleton_iff,
    integralL2_apply, setIntegral_univ]
  constructor
  · rintro ⟨hb, hmass, hsupp⟩
    exact ⟨hb, hmass, (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (hb.mono fun _ hx => hx.1)) hint.integrableOn).mp hsupp⟩
  · rintro ⟨hb, hmass, hsupp⟩
    exact ⟨hb, hmass, (integral_congr_ae hsupp).trans (by simp)⟩

def IsCappedDensity (μ : Measure Ω) (E : Set Ω) (H : ℝ) (h : Lp ℝ 2 μ) : Prop :=
  (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H) ∧ (∫ x, h x ∂μ) = 1 ∧
    h =ᵐ[μ.restrict Eᶜ] 0

theorem capped_density_norm_le (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω)
    (H : ℝ) (hH : 0 ≤ H) {h : Lp ℝ 2 μ} (hh : IsCappedDensity μ E H h) :
    ‖h‖ ≤ H := by
  exact Lp_norm_le_of_box μ H hH hh.1

/-- The capped density set has a convex compact image under any continuous
finite-dimensional moment map. -/
theorem capped_linear_image_convex_compact (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (H : ℝ) (hH : 0 ≤ H)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    (T : Lp ℝ 2 μ →L[ℝ] F) :
    Convex ℝ (T '' {h | IsCappedDensity μ E H h}) ∧
      IsCompact (T '' {h | IsCappedDensity μ E H h}) := by
  let D := capCarrier μ E hE H
  have hDens : {h | IsCappedDensity μ E H h} = D := by
    ext h
    exact (capCarrier_iff μ E hE H h).symm
  rw [hDens]
  have hD : IsClosed D := by
    apply IsClosed.inter
    · exact boxCarrier_closed μ H
    · exact (isClosed_singleton.preimage (integralL2 μ univ MeasurableSet.univ).continuous).inter
        (isClosed_singleton.preimage (integralL2 μ Eᶜ hE.compl).continuous)
  have hc : Convex ℝ D := by
    apply Convex.inter
    · exact boxCarrier_convex μ H
    · exact ((convex_singleton (1 : ℝ)).linear_preimage
        (integralL2 μ univ MeasurableSet.univ).toLinearMap).inter
          ((convex_singleton (0 : ℝ)).linear_preimage (integralL2 μ Eᶜ hE.compl).toLinearMap)
  have hb (x : Lp ℝ 2 μ) (hx : x ∈ D) : ‖x‖ ≤ H :=
    capped_density_norm_le μ E H hH ((capCarrier_iff μ E hE H x).mp hx)
  exact hilbert_convex_compact_moment_image T D hD hc H hb

/-- The moment image of the normalized densities supported on `E` and
bounded by `H` is compact. Each observable is represented by an L² vector. -/
theorem capped_moment_image_compact (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (H : ℝ) (hH : 0 ≤ H) {q : ℕ}
    (observable : Fin q → Lp ℝ 2 μ) :
    IsCompact {y : Fin q → ℝ | ∃ h : Lp ℝ 2 μ,
      (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H) ∧ (∫ x, h x ∂μ) = 1 ∧
      h =ᵐ[μ.restrict Eᶜ] 0 ∧ ∀ j, y j = inner ℝ (observable j) h} := by
  let T : Lp ℝ 2 μ →L[ℝ] (Fin q → ℝ) :=
    ContinuousLinearMap.pi (fun j => innerSL ℝ (observable j))
  have himage : {y : Fin q → ℝ | ∃ h : Lp ℝ 2 μ,
      (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H) ∧ (∫ x, h x ∂μ) = 1 ∧
      h =ᵐ[μ.restrict Eᶜ] 0 ∧ ∀ j, y j = inner ℝ (observable j) h} = T '' {h | IsCappedDensity μ E H h} := by
    ext y
    constructor
    · rintro ⟨x, hx, hm, hs, hxy⟩
      exact ⟨x, ⟨hx, hm, hs⟩, funext fun j => (hxy j).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx, hm, hs⟩ := (show IsCappedDensity μ E H x from hx)
      exact ⟨x, hx, hm, hs, fun _ => rfl⟩
  rw [himage]
  exact (capped_linear_image_convex_compact μ E hE H hH T).2

/-- A set of mass at least `1/H` carries a normalized density capped by
`H`. The same construction applies to the superlevel set in the separation
branch of the price theorem. -/
theorem capped_density_exists (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (H : ℝ)
    (hH : 0 < H) (hmass : 1 / H ≤ μ.real E) :
    ∃ h : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H) ∧
      (∫ x, h x ∂μ) = 1 ∧ h =ᵐ[μ.restrict Eᶜ] 0 := by
  have hm₀ : 0 < μ.real E := (by positivity : 0 < 1 / H).trans_le hmass
  let c : ℝ := 1 / μ.real E
  let h := indicatorConstLp 2 hE (measure_ne_top μ E) c
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  have hcH : c ≤ H := by
    dsimp [c]
    rw [div_le_iff₀ hm₀]
    have h := (div_le_iff₀ hH).mp hmass
    simpa [mul_comm] using h
  have hf : h =ᵐ[μ] E.indicator (fun _ => c) := indicatorConstLp_coeFn
  refine ⟨h, ?_, ?_, ?_⟩
  · filter_upwards [hf] with x hx
    by_cases hxE : x ∈ E <;> simp [hx, hxE, hc₀, hcH, hH.le]
  · rw [integral_congr_ae hf, integral_indicator hE, setIntegral_const, smul_eq_mul]
    dsimp [c]
    exact mul_one_div_cancel hm₀.ne'
  · filter_upwards [ae_restrict_of_ae (s := Eᶜ) hf, ae_restrict_mem hE.compl] with x hx hxc
    have hxE : x ∉ E := hxc
    simp [hx, hxE]

/-- A separating score with expectation strictly less than the threshold
for every capped density has superlevel mass at most `1/H` on its carrier. -/
theorem capped_score_superlevel_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (H : ℝ) (hH : 0 < H)
    (f : Lp ℝ 2 μ) (b : ℝ)
    (hsep : ∀ h : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ H) →
      (∫ x, h x ∂μ) = 1 → h =ᵐ[μ.restrict Eᶜ] 0 → inner ℝ f h < b) :
    μ.real (E ∩ {x | b ≤ f x}) ≤ 1 / H := by
  let A := E ∩ {x | b ≤ f x}
  have hA : MeasurableSet A := hE.inter (measurableSet_le measurable_const (Lp.stronglyMeasurable f).measurable)
  by_contra! hmass
  obtain ⟨h, hb, hmassOne, hsupp⟩ := capped_density_exists μ A hA H hH hmass.le
  have hzero : ∀ᵐ x ∂μ, x ∉ A → h x = 0 :=
    (ae_restrict_iff' hA.compl).mp hsupp
  have hzE : h =ᵐ[μ.restrict Eᶜ] 0 := by
    apply (ae_restrict_iff' hE.compl).mpr
    exact hzero.mono (fun x hx hxE => hx (fun hxA => hxE hxA.1))
  have hh : Integrable h μ := integrableOn_univ.1
    (integrableOn_Lp_of_measure_ne_top h (by norm_num) (measure_ne_top μ univ))
  have hfh : Integrable (fun x => f x * h x) μ := by
    simpa [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) h f
  have hle : ∫ x in A, b * h x ∂μ ≤ ∫ x in A, f x * h x ∂μ := by
    apply setIntegral_mono_ae_restrict (hh.const_mul b).integrableOn hfh.integrableOn
    filter_upwards [ae_restrict_of_ae (s := A) hb, ae_restrict_mem hA] with x hx hxA
    exact mul_le_mul_of_nonneg_right hxA.2 hx.1
  have hconst : ∫ x in A, b * h x ∂μ = b := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero
      (hzero.mono fun x hx hxA => by simp [hx hxA]), integral_const_mul, hmassOne, mul_one]
  have hscore : ∫ x in A, f x * h x ∂μ = inner ℝ f h := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero
      (hzero.mono fun x hx hxA => by simp [hx hxA]), L2.inner_def]
    simp [mul_comm]
  rw [hconst, hscore] at hle
  exact (not_lt_of_ge hle) (hsep h hb hmassOne hzE)

end Diffuse
