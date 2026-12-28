module

public import Joined.SectionClipControl
public import Joined.SectionNormalizationLimit
public import Joined.SectionPullbackBound
public import Joined.SectionScoreAgreement

@[expose] public section

/-! Assemble clipping, error control, and normalization on the typed
coupling for the growing-ends transfer. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace symmDiff
noncomputable section

namespace Diffuse

def sectionClip {M : ℕ} (L : ℕ) (v : Vec M) : Vec M :=
  if h : 0 < L ∧ 2*L ≤ M then
    centerVector (clipCoefficients v ⟨L-1,by omega⟩ ⟨M-L,by omega⟩)
  else 0

theorem section_clip_limits {M L : ℕ → ℕ} (u v : ∀ i, Vec (M i))
    (hL : ∀ᶠ i in atTop, 0 < L i ∧ 2*L i ≤ M i)
    (hu : ∀ i, Antitone (u i).ofLp ∧ (∑ j, u i j) = 0)
    (hv : ∀ i, ‖v i‖ ≤ 1)
    (hUV : Tendsto (fun i => ‖u i-v i‖) atTop (𝓝 0))
    (hProj : Tendsto (fun i => ‖(endPrefixSpan (M i) (L i)).starProjection (u i)‖) atTop (𝓝 0))
    (hRatio : Tendsto (fun i => (L i:ℝ)/M i) atTop (𝓝 0)) :
    let w (i : ℕ) := sectionClip (L i) (u i)
    Tendsto (fun i => ‖w i-v i‖) atTop (𝓝 0) ∧
    (∀ᶠ i in atTop, (∑ j, w i j) = 0 ∧ ∀ j, |w i j| ≤ 4/Real.sqrt (L i:ℝ)) ∧
    ∀ᶠ i in atTop, ‖u i‖ ≤ 2 := by
  intro w
  have hU : ∀ᶠ i in atTop, ‖u i‖ ≤ 2 := by
    filter_upwards [hUV.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with i hi
    have h := norm_add_le (u i-v i) (v i)
    rw [sub_add_cancel] at h
    linarith only [h,hv i,hi]
  have hP : ∀ᶠ i in atTop,
      ‖w i-u i‖^2 ≤ 4*‖(endPrefixSpan (M i) (L i)).starProjection (u i)‖^2+32*((L i:ℝ)/M i) ∧
      Antitone (w i).ofLp ∧ (∑ j, w i j) = 0 ∧ ∀ j, |w i j| ≤ 4/Real.sqrt (L i:ℝ) := by
    filter_upwards [hL,hU] with i hl hUi
    simp only [w,sectionClip,dite_eq_left hl]
    exact section_clip_center_approximation hl.1 hl.2 (u i) (hu i).1 (hu i).2 hUi
  have hB := (((hProj.pow 2).const_mul 4).add (hRatio.const_mul 32)).sqrt
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,Real.sqrt_zero] at hB
  have hWU : Tendsto (fun i => ‖w i-u i‖) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hB (Eventually.of_forall fun _ => norm_nonneg _)
      (hP.mono fun _ hi => Real.le_sqrt_of_sq_le hi.1)
  have hlim := hWU.add hUV
  rw [add_zero] at hlim
  exact ⟨squeeze_zero (fun _ => norm_nonneg _) (fun i => by
    simpa only [sub_add_sub_cancel] using norm_add_le (w i-u i) (u i-v i)) hlim,
    hP.mono (fun _ h => h.2.2),hU⟩

set_option maxHeartbeats 1100000 in
theorem section_centered_score_agreement {ι T : ℕ → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] [∀ i, MeasurableSpace (T i)]
    {M L : ℕ → ℕ}
    (μ : ∀ i, Measure (T i × Finset (ι i ⊕ Fin (M i)) × Vec (M i)))
    [∀ i, IsProbabilityMeasure (μ i)]
    (ζ : ∀ i, ι i → ℝ) (z : ∀ i, T i → ℝ) (u v : ∀ i, Vec (M i))
    (j : ∀ i, T i → ℕ) (d : ℕ → ℕ)
    (P σ r A : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ᶠ i in atTop, 0 < L i ∧ 2*L i ≤ M i)
    (hu : ∀ i, Antitone (u i).ofLp ∧ (∑ j, u i j) = 0)
    (hv : ∀ i, ‖v i‖ ≤ 1)
    (hUV : Tendsto (fun i => ‖u i-v i‖) atTop (𝓝 0))
    (hProj : Tendsto (fun i => ‖(endPrefixSpan (M i) (L i)).starProjection (u i)‖) atTop (𝓝 0))
    (hRatio : Tendsto (fun i => (L i:ℝ)/M i) atTop (𝓝 0))
    (hPos : ∀ᶠ i in atTop, 0 < P i ∧ 0 < σ i ∧ 0 < r i ∧ 0 ≤ A i)
    (hZ : ∀ i, Measurable (z i))
    (hLaw : ∀ i, (μ i).map (fun x => x.2.2) = stdGaussian (Vec (M i)))
    (hCDF : ∀ a, Tendsto (fun i => (μ i).real {x | z i x.1+⟪v i,x.2.2⟫ ≤ a})
      atTop (𝓝 (cdf (gaussianReal 0 1) a)))
    (bad : ∀ i, Set (T i × Finset (ι i ⊕ Fin (M i)) × Vec (M i)))
    (hBad : Tendsto (fun i => (μ i).real (bad i)) atTop (𝓝 0))
    (hBridge : ∀ᶠ i in atTop, ∀ x ∉ bad i,
      x.2.1.card = d i ∧ x.2.1.toRight.card = j i x.1 ∧
      z i x.1 = (∑ k ∈ x.2.1.toLeft, ζ i k)/P i-(∑ k, ζ i k)/(r i*P i) ∧
      ∀ y ≤ M i, |centeredPrefix x.2.1.toRight ((j i x.1:ℝ)/M i) y-σ i*⟪prefixVec (M i) y,x.2.2⟫| ≤
        C*(A i+Real.log (2+(min y (M i-y):ℕ)/r i)))
    (hClipErr : Tendsto (fun i =>
      (4*C*(A i+Real.log (2+(L i:ℝ)/r i)+4))/(σ i*Real.sqrt (L i:ℝ))) atTop (𝓝 0))
    (hCenterErr : Tendsto (fun i => |(∑ k, ζ i k)/P i| *
      |1/r i-(d i:ℝ)/((Fintype.card (ι i):ℝ)+M i)|) atTop (𝓝 0)) :
    let w (i : ℕ) := sectionClip (L i) (u i)
    let N (i : ℕ) := (Fintype.card (ι i):ℝ)+M i
    let m (i : ℕ) := (∑ k, ζ i k)/(N i*P i)
    let c (i : ℕ) (k : ι i ⊕ Fin (M i)) :=
      sectionJoinedScore (ζ i) (w i).ofLp (P i) (σ i) k-m i
    Tendsto (fun i => ‖w i-v i‖) atTop (𝓝 0) ∧
    (∀ᶠ i in atTop, (∑ j, w i j) = 0 ∧ ∀ j, |w i j| ≤ 4/Real.sqrt (L i:ℝ)) ∧
    Tendsto (fun i => (μ i).real ({x | (∑ k ∈ x.2.1, c i k) ≤ 0} ∆
      {x | z i x.1+⟪v i,x.2.2⟫ ≤ 0})) atTop (𝓝 0) := by
  intro w N m c
  obtain ⟨hNorm,hCoord,hBound⟩ := section_clip_limits u v hL hu hv hUV hProj hRatio
  refine ⟨hNorm,hCoord,?_⟩
  let F (i : ℕ) (x : T i × Finset (ι i ⊕ Fin (M i)) × Vec (M i)) := ∑ k ∈ x.2.1, c i k
  let G (i : ℕ) (x : T i × Finset (ι i ⊕ Fin (M i)) × Vec (M i)) := x.2.2
  let Z (i : ℕ) (x : T i × Finset (ι i ⊕ Fin (M i)) × Vec (M i)) := z i x.1
  let e (i : ℕ) := (4*C*(A i+Real.log (2+(L i:ℝ)/r i)+4))/(σ i*Real.sqrt (L i:ℝ)) +
    |(∑ k, ζ i k)/P i| * |1/r i-(d i:ℝ)/N i|
  have he : Tendsto e atTop (𝓝 0) := by simpa only [add_zero] using hClipErr.add hCenterErr
  have hE : ∀ᶠ i in atTop, ∀ x ∉ bad i, |F i x-(Z i x+⟪w i,G i x⟫)| ≤ e i := by
    filter_upwards [hBridge,hL,hPos,hBound] with i hb hl hp hu₁
    intro x hx
    obtain ⟨hCard,hK,hZx,hBr⟩ := hb x hx
    have h := section_pullback_bound hl.1 hl.2 x.2.1 hK (ζ i) (u i) (hu i).1
      x.2.2 (P i) (σ i) (r i) (A i) C hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hC hBr
    dsimp only at h
    have hw : w i = centerVector (clipCoefficients (u i) ⟨L i-1,by omega⟩ ⟨M i-L i,by omega⟩) := by
      simp only [w,sectionClip,dite_eq_left hl]
    have herr : |F i x-(Z i x+⟪w i,G i x⟫)| ≤
        2*C*‖u i‖*(A i+Real.log (2+(L i:ℝ)/r i)+4)/(σ i*Real.sqrt (L i:ℝ)) +
        |(∑ k, ζ i k)/P i| * |1/r i-(d i:ℝ)/N i| := by
      simpa only [F,c,hw,Z,G,hZx,hCard,m,N] using h
    refine herr.trans (add_le_add_left ?_ _)
    have hlog : 0 ≤ Real.log (2+(L i:ℝ)/r i) :=
      Real.log_nonneg (by linarith only [div_nonneg (Nat.cast_nonneg (L i)) hp.2.2.1.le])
    have hA : 0 ≤ A i+Real.log (2+(L i:ℝ)/r i)+4 := by linarith only [hlog,hp.2.2.2]
    have hC' : 0 ≤ 2*C := mul_nonneg (by norm_num) hC
    apply div_le_div_of_nonneg_right _
      (mul_nonneg hp.2.1.le (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_right
      (show 2*C*‖u i‖ ≤ 4*C by linarith only [mul_le_mul_of_nonneg_left hu₁ hC']) hA
  exact section_score_agreement μ G (by intro i; unfold G; fun_prop) hLaw v w hNorm Z F
    (fun i => ((hZ i).comp measurable_fst).add
      ((innerSL ℝ (v i)).continuous.measurable.comp (measurable_snd.comp measurable_snd)))
    hCDF bad hBad e he hE

end Diffuse
