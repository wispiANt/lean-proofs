module

public import Chord.ChordMatchedCoordinate
public import Chord.ChordMatchedCovarianceComparison
public import Chord.ChordMatchedDensityConvexity
public import Chord.ChordNegativeMomentSupport
public import Chord.ChordNegativeRatioMoments
public import Chord.ChordStrictCovariance

@[expose] public section

open Set MeasureTheory Filter

namespace Chord.AnalyticKernel

private theorem covariance_congr_right {μ : Measure ℝ} {f g u : ℝ → ℝ}
    (h : f =ᵐ[μ] g) : realCovariance μ u f = realCovariance μ u g := by
  unfold realCovariance
  rw [integral_congr_ae h,integral_congr_ae (h.mono (fun _ hx => congrArg (_ * ·) hx))]

theorem curveSignedIntegral_tau_second_lower {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) (hm : p.1 < 1/2) {L : ℝ}
    (hLevel : chordTiltRatio d p.1 p.2.1 (p.2.2/(d : ℝ)) = L)
    (hSign : curveSignedIntegral d p L (curveTau d p.1 p.2.2) ≤ 0) :
    let ν := negativeMomentMeasure d p
    let u (a : ℝ) := curveTau d p.1 p.2.2 (-a)
    let post (a : ℝ) := (u a)^2
    let K := p.2.2*realCovariance ν post id/realCovariance ν u id
    0 < realCovariance ν u id ∧
      K*curveSignedIntegral d p L (curveTau d p.1 p.2.2) ≤
        p.2.2*curveSignedIntegral d p L (fun s => (curveTau d p.1 p.2.2 s)^2) := by
  intro ν u post K
  letI : IsProbabilityMeasure ν := negativeMomentMeasure_probability hd hp
  let m := p.1
  let δ := p.2.1
  let V := p.2.2
  let v := V/(d : ℝ)
  let Z := ∫ a in Ioi 0, curveWeight d m δ V (-a)
  let inv (t : ℝ) := t/(1-v*t)
  let N (t : ℝ) := halfKernelInverse hp.1.1 (inv t)
  let P := matchedPositiveEndpoint hp.1.2
  let R := matchedDensityRatio m δ
  let R₀ (a : ℝ) := R (N (u a)+P (N (u a)))
  let r := negativeMatchedRatio hp.1 δ
  have hZ : 0 < Z := negativeMomentMeasure_pos_mass hd hp
  have hv : 0 < v := div_pos hp.2.2 (Nat.cast_pos.mpr hd)
  have hV : 0 < V := hp.2.2
  have hmass : ∀ᵐ a ∂ν, a ∈ Ioi (0 : ℝ) := negativeMomentMeasure_ae_pos d p
  have hu : ∀ᵐ a ∂ν, u a ∈ Ioo 0 (1/v) :=
    hmass.mono fun a ha => negativeVarianceCoordinate_range hd m hV ha
  have hinv := varianceInverse_strictMonoOn hv
  have hinvpos : MapsTo inv (Ioo 0 (1/v)) (Ioi 0) := fun _ ht => varianceInverse_pos hv ht
  have hN : StrictMonoOn N (Ioo 0 (1/v)) :=
    (halfKernelInverse_strictMonoOn hp.1.1).comp hinv hinvpos
  have hNI : MapsTo N (Ioo 0 (1/v)) (Ioi 0) :=
    fun _ ht => (halfKernelInverse_spec hp.1.1 (hinvpos ht)).1
  have hP := matchedPositiveEndpoint_strictMonoOn hp.1.2
  have hPpos (a : ℝ) (ha : a ∈ Ioi 0) : 0 < P a :=
    (matchedPositiveEndpoint_pos_le hp.1.2 hm.le (mem_Ioi.mp ha)).1
  have hNP₀ : StrictMonoOn (fun a => a+P a) (Ioi 0) := fun _ ha _ hb hab =>
    add_lt_add hab (hP ha hb hab)
  have hS : StrictMonoOn (fun a => N a+P (N a)) (Ioo 0 (1/v)) := hNP₀.comp hN hNI
  have hSJ : MapsTo (fun a => N a+P (N a)) (Ioo 0 (1/v)) (Ioi 0) :=
    fun a ha => mem_Ioi.mpr (add_pos (mem_Ioi.mp (hNI ha)) (hPpos (N a) (hNI ha)))
  have hn (a : ℝ) (ha : a ∈ Ioi 0) : N (u a) = a := by
    unfold N inv
    rw [varianceInverse_tau hV.le,halfKernelInverse_of_halfKernel hp.1.1 ha]
  have hNae : (fun a => N (u a)) =ᵐ[ν] id := hmass.mono hn
  have hPae : (fun a => P (N (u a))) =ᵐ[ν] P :=
    hNae.mono (fun a h => congrArg P h)
  have hSae : (fun a => N (u a)+P (N (u a))) =ᵐ[ν] (fun a => a+P a) :=
    hNae.mono (fun a h => by change N (u a) = a at h; change N (u a)+P (N (u a)) = a+P a; rw [h])
  have hRae : R₀ =ᵐ[ν] r := by
    filter_upwards [hmass] with a ha
    unfold R₀ r R
    rw [hn a ha]
    have ht := halfKernel_pos m ha
    have he : a+P a = facingDistance hp.1.1 hp.1.2 (halfKernel m a) := by
      unfold P matchedPositiveEndpoint facingDistance
      rw [halfKernelInverse_of_halfKernel hp.1.1 ha,add_comm]
    rw [he,matchedDensityRatio_eq hp.1.1 hp.1.2 ht]
    rfl
  have hU := NegativeMomentGrowth.tau hd m hV
  have hU₂ : NegativeMomentGrowth post := by
    simpa only [post,pow_two] using hU.mul hU
  let hx := NegativeMomentGrowth.coordinate
  have hG := NegativeMomentGrowth.matchedPositiveEndpoint hp.1.2 hm.le
  have hMom {f g : ℝ → ℝ} (hf : NegativeMomentGrowth f) (he : g =ᵐ[ν] f) :
      CovarianceMoments ν u g :=
    ⟨(hf.integrable_negativeMomentMeasure hd hp).congr he.symm,
      ((hU.mul hf).integrable_negativeMomentMeasure hd hp).congr
        (he.symm.mono fun _ hx => congrArg (_ * ·) hx),
      ((hU₂.mul hf).integrable_negativeMomentMeasure hd hp).congr
        (he.symm.mono fun _ hx => congrArg (_ * ·) hx)⟩
  have hR₁ := negativeMatchedRatio_integrable hd hp 1
  have hR₂ := negativeMatchedRatio_integrable hd hp 2
  have hR₀ := negativeMatchedRatio_integrable hd hp 0
  have hMomR : CovarianceMoments ν u R₀ := by
    refine ⟨?_,?_,?_⟩
    · simp only [pow_zero,one_mul] at hR₀
      exact hR₀.congr hRae.symm
    · simp only [pow_one] at hR₁
      exact hR₁.congr (hRae.symm.mono fun _ hx => congrArg (_ * ·) hx)
    · exact hR₂.congr (hRae.symm.mono fun _ hx => congrArg (_ * ·) hx)
  have hstrict {f : ℝ → ℝ} (hf : NegativeMomentGrowth f) (hmono : StrictMonoOn f (Ioi 0)) :
      0 < realCovariance ν u f := by
    apply realCovariance_pos_of_strictMonoOn measurableSet_Ioi hmass
      (negativeVarianceCoordinate_strictMonoOn m hV.le) hmono
      (U := Ioo 1 2) (W := Ioo 2 3)
    · exact fun x hx => (by norm_num : (0 : ℝ) < 1).trans hx.1
    · exact fun x hx => (by norm_num : (0 : ℝ) < 2).trans hx.1
    · exact fun _ hx _ hy => hx.2.trans hy.1
    · exact negativeMomentMeasure_Ioo_pos hd hp (by norm_num) (by norm_num)
    · exact negativeMomentMeasure_Ioo_pos hd hp (by norm_num) (by norm_num)
    · exact hU.integrable_negativeMomentMeasure hd hp
    · exact hf.integrable_negativeMomentMeasure hd hp
    · exact (hU.mul hf).integrable_negativeMomentMeasure hd hp
  have hCovX := hstrict hx (fun _ _ _ _ h => h)
  have hCovN : 0 < realCovariance ν u (fun a => N (u a)) := by
    rwa [covariance_congr_right hNae]
  have hCovS : 0 < realCovariance ν u (fun a => N (u a)+P (N (u a))) := by
    rw [covariance_congr_right hSae]
    exact hstrict (hx.add hG) hNP₀
  have e₁ := curveSignedIntegral_tau_power_negativeCovariance hd hp hLevel 1
  simp only [pow_one] at e₁
  change curveSignedIntegral d p L (curveTau d m V) = Z*realCovariance ν u r at e₁
  have hCovR : realCovariance ν u R₀ ≤ 0 := by
    rw [covariance_congr_right hRae]
    rw [e₁] at hSign
    exact nonpos_of_mul_nonpos_right hSign hZ
  have h := matched_covariance_comparison hu hN hNI (matchedPositiveEndpoint_concave hp.1.1 hm.le)
    hS hSJ (matchedDensityRatio_convex hp.1.1 hm δ)
    (hU.integrable_negativeMomentMeasure hd hp) (hU₂.integrable_negativeMomentMeasure hd hp)
    (hMom hx hNae) (hMom hG hPae) hMomR hV.le hCovN hCovS hCovR
  change (V*realCovariance ν post (fun a => N (u a))/realCovariance ν u (fun a => N (u a)))*
    realCovariance ν u R₀ ≤ V*realCovariance ν post R₀ at h
  rw [covariance_congr_right hNae,covariance_congr_right hNae,
    covariance_congr_right hRae,covariance_congr_right hRae] at h
  refine ⟨hCovX,?_⟩
  have e₂ := curveSignedIntegral_tau_power_negativeCovariance hd hp hLevel 2
  change curveSignedIntegral d p L (fun s => (curveTau d m V s)^2) =
    Z*realCovariance ν post r at e₂
  rw [e₁,e₂]
  unfold K
  nlinarith only [mul_le_mul_of_nonneg_left h hZ.le]

end Chord.AnalyticKernel
