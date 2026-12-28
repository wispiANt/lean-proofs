module

public import Chord.ChordCommonSignedMoments
public import Chord.ChordNegativeMomentMeasure

@[expose] public section

/-! Express the positive-half moments on the original negative
coordinate, with the density ratio at the matched kernel value. -/

open Set MeasureTheory Filter

namespace Chord

private theorem integrableOn_halfKernel_change_back {a : ℝ} (ha : 0 < a) (F W : ℝ → ℝ)
    (hI : IntegrableOn
      (fun t => W t*F (halfKernelInverse ha t)/halfKernelSlope a (halfKernelInverse ha t))
      (Ioi 0)) : IntegrableOn (fun s => W (halfKernel a s)*F s) (Ioi 0) := by
  rw [← halfKernel_image_Ioi ha,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
      (fun s _ => (hasDerivAt_halfKernelSlope_input a s).hasDerivWithinAt)
      ((halfKernel_strictMonoOn a).monotoneOn.mono (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0))] at hI
  apply hI.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only [smul_eq_mul]
  rw [halfKernelInverse_of_halfKernel ha ht,mul_comm (halfKernelSlope a t),
    div_mul_cancel₀ _ (halfKernelSlope_pos a ht).ne']

namespace AnalyticKernel

noncomputable def negativeMatchedRatio {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (δ a : ℝ) : ℝ :=
  let t := halfKernel m a
  kernelDensity (sub_pos.mpr hm.2) (1-δ) t/kernelDensity hm.1 δ t

theorem negativeMatchedRatio_power_integral {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) (k : ℕ) :
    let T := curveWeight d p.1 p.2.1 p.2.2
    let τ := curveTau d p.1 p.2.2
    let r := negativeMatchedRatio hp.1 p.2.1
    IntegrableOn (fun a => T (-a)*((τ (-a))^k*r a)) (Ioi 0) ∧
      (∫ a in Ioi 0, T (-a)*((τ (-a))^k*r a)) =
        ∫ a in Ioi 0, T a*(τ a)^k := by
  intro T τ r
  let m := p.1
  let δ := p.2.1
  let V := p.2.2
  let v := V/(d : ℝ)
  let N := kernelDensity hp.1.1 δ
  let P := kernelDensity (sub_pos.mpr hp.1.2) (1-δ)
  let W (t : ℝ) := (t/(1+v*t))^k*ratioWeight d v t
  let F (a : ℝ) := Real.exp ((m+δ-1)*a)*r a
  let J (t : ℝ) := W t*F (halfKernelInverse hp.1.1 t)/halfKernelSlope m (halfKernelInverse hp.1.1 t)
  have hJ (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : J t = W t*P t := by
    have hi := (halfKernelInverse_spec hp.1.1 (mem_Ioi.mp ht)).2
    have hn := (kernelDensity_pos hp.1.1 δ (mem_Ioi.mp ht)).ne'
    change W t*(Real.exp ((m+δ-1)*halfKernelInverse hp.1.1 t)*
      (P (halfKernel m (halfKernelInverse hp.1.1 t))/
        N (halfKernel m (halfKernelInverse hp.1.1 t))))/
          halfKernelSlope m (halfKernelInverse hp.1.1 t) = W t*P t
    rw [hi]
    change W t*(Real.exp ((m+δ-1)*halfKernelInverse hp.1.1 t)*(P t/N t))/
      halfKernelSlope m (halfKernelInverse hp.1.1 t) = W t*P t
    rw [show W t*(Real.exp ((m+δ-1)*halfKernelInverse hp.1.1 t)*(P t/N t))/
        halfKernelSlope m (halfKernelInverse hp.1.1 t) = W t*(N t*(P t/N t)) by
      unfold N kernelDensity
      ring]
    rw [mul_comm (N t) (P t/N t),div_mul_cancel₀ _ hn]
  have he (a : ℝ) (_ha : a ∈ Ioi (0 : ℝ)) :
      W (halfKernel m a)*F a = T (-a)*((τ (-a))^k*r a) := by
    unfold W F ratioWeight T τ curveWeight curveTau curveDenominator
    rw [halfKernel_eq_g_neg]
    change (g m (-a)/(1+v*g m (-a)))^k*(1/(1+v*g m (-a))^(d+1))*
      (Real.exp ((m+δ-1)*a)*r a) =
        Real.exp ((1-m-δ)*(-a))/(1+v*g m (-a))^(d+1)*
          ((g m (-a)/(1+v*g m (-a)))^k*r a)
    rw [show (1-m-δ)*(-a) = (m+δ-1)*a by ring]
    ring
  have hP₀ : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m) := by
    have h := hp.2.1.1
    push_cast
    change -(d : ℝ)*(1-m) < δ at h
    linarith only [h]
  have hv : 0 < v := div_pos hp.2.2 (Nat.cast_pos.mpr hd)
  have hP : IntegrableOn (fun t => ratioWeight d v t*P t) (Ioi 0) :=
    kernelDensity_weight_integrable (sub_pos.mpr hp.1.2) hv hP₀
  have hPW : IntegrableOn (fun t => W t*P t) (Ioi 0) := by
    apply (commonVarianceCoordinate_power_integrable hv hP k).congr_fun _ measurableSet_Ioi
    intro t _
    unfold W
    ring
  have hI := integrableOn_halfKernel_change_back hp.1.1 F W
    (hPW.congr_fun (fun t ht => (hJ t ht).symm) measurableSet_Ioi)
  refine ⟨hI.congr_fun he measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_halfKernel_change hp.1.1,
    setIntegral_congr_fun measurableSet_Ioi hJ]
  have hPos := curve_tau_power_halfLine_change true (d := d) (k := k)
    (δ := δ) (V := V) hp.1
  simp only [ite_true,one_mul] at hPos
  refine Eq.trans ?_ hPos.symm
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  unfold W
  ring

theorem negativeMatchedRatio_integrable {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) (k : ℕ) :
    Integrable (fun a => (curveTau d p.1 p.2.2 (-a))^k*negativeMatchedRatio hp.1 p.2.1 a)
      (negativeMomentMeasure d p) := by
  let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (-a)
  have hi : IntegrableOn T (Ioi 0) := by
    simpa only [mul_one] using (NegativeMomentGrowth.constant 1).integrableOn_weight hd hp
  have hpos : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)), 0 < T a :=
    Eventually.of_forall fun a => curveWeight_pos d p.1 p.2.1 (-a) hp.2.2.le
  apply (integrable_densityTilt_iff hpos hi).mpr
  exact (negativeMatchedRatio_power_integral hd hp k).1

theorem curveSignedIntegral_tau_power_negativeCovariance {d : ℕ} (hd : 0 < d)
    {p : CurveParameters} (hp : p ∈ curveParameterDomain d) {L : ℝ}
    (hLevel : chordTiltRatio d p.1 p.2.1 (p.2.2/(d : ℝ)) = L) (k : ℕ) :
    let T (a : ℝ) := curveWeight d p.1 p.2.1 p.2.2 (-a)
    let τ := curveTau d p.1 p.2.2
    let ν := negativeMomentMeasure d p
    let r := negativeMatchedRatio hp.1 p.2.1
    curveSignedIntegral d p L (fun s => (τ s)^k) =
      (∫ a in Ioi 0, T a)*realCovariance ν (fun a => (τ (-a))^k) r := by
  intro T τ ν r
  let Z := ∫ a in Ioi 0, T a
  have hZ : 0 < Z := negativeMomentMeasure_pos_mass hd hp
  have h₀ := (negativeMatchedRatio_power_integral hd hp 0).2
  simp only [pow_zero,one_mul,mul_one] at h₀
  have hratio : ∫ a, r a ∂ν = L := by
    rw [negativeMomentMeasure_integral hp,h₀]
    have hv := div_pos hp.2.2 (Nat.cast_pos.mpr hd)
    have h := (chordCurveResidual_eq_zero_iff p.1 p.2.1 p.2.2 L hv hp.1.1 hp.2.1.2).mpr hLevel
    unfold chordCurveResidual at h
    rw [sub_eq_zero.mp h]
    exact mul_div_cancel_right₀ L hZ.ne'
  unfold realCovariance
  rw [hratio,negativeMomentMeasure_integral hp,negativeMomentMeasure_integral hp,
    (negativeMatchedRatio_power_integral hd hp k).2]
  unfold curveSignedIntegral
  change (∫ a in Ioi 0, curveWeight d p.1 p.2.1 p.2.2 a*(τ a)^k) -
    L*(∫ a in Ioi 0, T a*(τ (-a))^k) =
    Z*((∫ a in Ioi 0, curveWeight d p.1 p.2.1 p.2.2 a*(τ a)^k)/Z -
      (∫ a in Ioi 0, T a*(τ (-a))^k)/Z*L)
  field_simp [hZ.ne'] <;> ring

end AnalyticKernel
end Chord
