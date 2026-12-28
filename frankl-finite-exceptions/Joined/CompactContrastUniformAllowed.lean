module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Joined.CompactCompensatedContrastEnvelope
public import Joined.ContrastMixture
public import Joined.ContrastSmallVariance
public import Joined.ContrastSmooth

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff

namespace Window.Pairs
noncomputable section

/-- The compensated contrast weight in §32.3 is allowed with a single
variance threshold and a single Gaussian derivative constant across
the full range of the correlation parameter. -/
theorem compact_contrast_weight_allowed_uniform (lo hi κ C δ : ℝ) (l b η : ℝ → ℝ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1/4) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hld : ContDiff ℝ 8 l) (hbd : ContDiff ℝ 8 b) (hηd : ContDiff ℝ 8 η)
    (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1) (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1)
    (hη : ∀ w, 0 ≤ η w ∧ η w ≤ 1)
    (hbone : ∀ t, |t| ≤ δ/2 → b t = 1)
    (hlzero : ∀ t, |t| ≤ δ → l t = 0)
    (hlone : ∀ t, 2*δ ≤ |t| → l t = 1)
    (hbsupp : ∀ t, δ < |t| → b t = 0)
    (hηsupp : ∀ w, 2 ≤ |w| → η w = 0) :
    ∃ K v₀ : ℝ, 0 ≤ K ∧ 0 < v₀ ∧
      ∀ d : ℝ, lo ≤ d → d ≤ hi → ∀ (a : ℝ) (v : ℝ≥0), 0 ≤ a → a ≤ 1/2 → (v : ℝ) ≤ v₀ →
        let V := (contrastVariance a v).toNNReal
        let H := fun t => contrastWeight a d v t - κ*contrastWeight a (4*d) v t
        let A := fun t => C*Real.sqrt (1+t^2)
        let F := compensatedWeight (gaussianReal 0 V) H l b A η κ
        AllowedWeight F V K (lo/10) := by
  have hhi : 0 < hi := hlo.trans_le hlh
  let A (t : ℝ) := C*Real.sqrt (1+t^2)
  have hAd : ContDiff ℝ 8 A := contDiff_const.mul
    ((show ContDiff ℝ 8 (fun t : ℝ => 1+t^2) by fun_prop).sqrt (fun t => by positivity))
  have hA (t : ℝ) : |A t| ≤ C*(1+|t|) := by
    dsimp [A]
    rw [abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hC
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [sq_abs t, abs_nonneg t]
  obtain ⟨K,hK,hjets⟩ := compact_compensated_contrast_envelope lo hi κ C δ (2*δ) 1 l b η
    hlo hlh hκ hκ₁ hC hδ.le (by positivity) hld hbd hηd hl hη (fun t ht => hlone t ht.le)
    hbsupp hηsupp
  let low := Real.exp (-(hi*δ^2))/2
  have hlow : 0 < low := by dsimp [low]; positivity
  obtain ⟨aB,haB,VB,hVB,hBtail⟩ :=
    small_tail_numeric 0 (δ/2) 1 (1/2) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨aM,haM,VM,hVM,hMtail⟩ := small_tail_numeric (2*C) δ
    (2*(2*Real.exp (2*C))) low hδ (by positivity) hlow
  let B₀ := min 1 (min VB VM)
  let v₀ := min (1/(32*hi)) (B₀/3)
  have hB₀ : 0 < B₀ := lt_min (by norm_num) (lt_min hVB hVM)
  refine ⟨K,v₀,hK,lt_min (by positivity) (by positivity),?_⟩
  intro d hlower hdh a v ha ha₁ hv V H A' F
  have hsmall : d*(v:ℝ) ≤ 1/32 := by
    have h := hv.trans (min_le_left _ _)
    have hh := (le_div_iff₀ (by positivity : 0 < 32*hi)).mp h
    linarith only [hh,mul_le_mul_of_nonneg_right hdh v.coe_nonneg]
  have hVeq : (V : ℝ) = 2*(1+a)*(v:ℝ) := by
    dsimp [V,contrastVariance]
    exact max_eq_left (by positivity)
  have hV : (V:ℝ) ≤ B₀ := by
    have h := hv.trans (min_le_right _ _)
    rw [hVeq]
    have hh := mul_le_mul_of_nonneg_right (show 2*(1+a) ≤ 3 by linarith)
      (show 0 ≤ (v:ℝ) by positivity)
    linarith only [h,hh]
  have hV₁ := hV.trans (min_le_left _ _)
  have hVb := hV.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hVm := hV.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hHm,hH,hlow',hHmass⟩ := contrast_mixture_bounds a d κ δ v ha ha₁ (hlo.trans_le hlower) hκ hκ₁ hsmall
  have hH' (t : ℝ) : 0 ≤ H t ∧ H t ≤ 2 := (hH t).2
  have hBl := contrast_bump_mean_lower V b δ aB hbd.continuous.measurable hb hbone haB
  have hBt := hBtail V V.coe_nonneg hVb
  simp only [one_mul,zero_add] at hBt
  have hbmass : 1/2 ≤ ∫ t, b t ∂gaussianReal 0 V := by linarith only [hBl,hBt]
  have hMt := hMtail V V.coe_nonneg hVm
  obtain ⟨hF0,hFpos,hFmass,hFtail⟩ :=
    compensated_gaussian_positivity V H l b A η κ C 2 δ low aM (by linarith) hC (by norm_num) haM
      hHm hld.continuous.measurable hbd.continuous.measurable hAd.continuous.measurable
      hηd.continuous hH' hl hb hη hA hlzero hbsupp hηsupp (fun t ht => le_trans
        (show low ≤ Real.exp (-(d*δ^2))/2 by unfold low; gcongr) (hlow' t ht)) hHmass hbmass
      (by simpa only [mul_assoc] using hMt)
  have hHd : ContDiff ℝ 8 H := by dsimp [H,contrastWeight]; fun_prop
  have hsmooth :=
    compensated_derivative_smooth V H l b A η κ C 2 hC (by norm_num) hHd hld hbd hAd hηd
      hH' hl hA hη hηsupp
  exact ⟨by positivity, hF0,hFpos,hFmass,hsmooth,
    fun i hi t w => by simpa only [neg_mul] using hjets d hlower hdh a v ha ha₁ hsmall hV₁ hbmass i hi t w,
    fun t w₁ w₂ h₁ h₂ => (hFtail t w₁ h₁).trans (hFtail t w₂ h₂).symm⟩

end
end Window.Pairs
