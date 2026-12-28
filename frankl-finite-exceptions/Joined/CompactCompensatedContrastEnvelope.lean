module

public import Joined.CompactLocalizedContrastEnvelope
public import Joined.ContrastCorrectionJets
public import Joined.ContrastDerivative
public import Joined.NormalizedBumpJets

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff

namespace Window.Pairs
noncomputable section

/-- The variance-uniform Gaussian decay assertion for the derivative
of the compensated contrast primitive of §32.3. The bounds are fixed
before varying the variance. -/
theorem compact_compensated_contrast_envelope
    (lo upper κ C δ R Vmax : ℝ) (l b η : ℝ → ℝ)
    (hlo : 0 < lo) (hlh : lo ≤ upper) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1/4) (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hld : ContDiff ℝ 8 l) (hbd : ContDiff ℝ 8 b) (hηd : ContDiff ℝ 8 η)
    (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1) (hη : ∀ w, 0 ≤ η w ∧ η w ≤ 1)
    (hlone : ∀ t, R < |t| → l t = 1) (hbsupp : ∀ t, δ < |t| → b t = 0)
    (hηsupp : ∀ w, 2 ≤ |w| → η w = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℝ, lo ≤ d → d ≤ upper → ∀ (a : ℝ) (v : ℝ≥0), 0 ≤ a → a ≤ 1/2 → d*(v : ℝ) ≤ 1/32 →
      let V := (contrastVariance a v).toNNReal
      let H := fun x => contrastWeight a d v x - κ*contrastWeight a (4*d) v x
      let A := fun x => C * Real.sqrt (1+x^2)
      let F := compensatedWeight (gaussianReal 0 V) H l b A η κ
      (V : ℝ) ≤ Vmax → 1/2 ≤ (∫ t, b t ∂gaussianReal 0 V) →
      ∀ i ≤ 8, ∀ t w,
        ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => deriv (F p.1) p.2) (t,w)‖ ≤
          K * Real.exp (-(lo/10)*t^2) := by
  have hhi : 0 < upper := hlo.trans_le hlh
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
  obtain ⟨Kloc,hKloc,hLoc⟩ := compact_localized_contrast_envelope lo upper κ C R l η hlo hlh hκ hκ₁ hC hR hld hηd hlone hηsupp
  obtain ⟨Km,hKm,hMom⟩ := contrast_correction_jet_bound l A η C 2 Vmax hC (by norm_num)
    hld.continuous.measurable hAd.continuous.measurable hl hA hηd hηsupp
  obtain ⟨Kb,hKb,hBump⟩ := normalized_bump_jet_bound b 8 hbd δ (lo/10) hδ (by positivity) hbsupp
  let T := 3*((8:ℕ).factorial : ℝ)*(1+8*upper)^8
  let Kbase := T*((8:ℕ).factorial : ℝ)*Real.exp (1+1/(2*(lo/5)))
  let Krem := (2:ℝ)^8*Kb*Km
  let K := (Kbase+Kloc+Krem)/(1-κ)
  have hκp : 0 < 1-κ := by linarith
  refine ⟨K, by dsimp [K,Kbase,T,Krem]; positivity, ?_⟩
  intro d hlower hdh a v ha ha₁ hv V H A' F hV hmass i hi t w
  let μ := gaussianReal 0 V
  let bmass := ∫ x, b x ∂μ
  let m (w : ℝ) := ∫ x, l x*H x*(η w*(Real.exp (A x*w)-1)) ∂μ
  have ⟨hHmeas,hH,_,_⟩ := contrast_mixture_bounds a d κ δ v ha ha₁ (hlo.trans_le hlower) hκ hκ₁ hv
  have hH₂ (s : ℝ) : 0 ≤ H s ∧ H s ≤ 2 := (hH s).2
  have hHd : ContDiff ℝ 8 H := by dsimp [H,contrastWeight]; fun_prop
  have hm := contrast_correction_smooth V H l A η C 2 hC (by norm_num)
    hHmeas hld.continuous.measurable hAd.continuous.measurable hH₂ hl hA hηd
  let π : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let ρ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let U (p : ℝ × ℝ) := H p.1
  let X (p : ℝ × ℝ) := (H p.1*l p.1)*(η p.2*(Real.exp (A p.1*p.2)-1))
  let Y (p : ℝ × ℝ) := (b p.1/bmass)*m p.2
  let W (s : ℝ) := (2*Real.exp (2*C))*Real.exp (2*C*|s|)
  have hW : Integrable W μ := (contrast_exp_abs_integrable V (2*C)).const_mul _
  have hdom := contrast_envelope H l A η C 2 hC
    (fun s => by rw [abs_of_nonneg (hH₂ s).1]; exact (hH₂ s).2)
    (fun s => by rw [abs_of_nonneg (hl s).1]; exact (hl s).2) hA
    (fun s => by rw [abs_of_nonneg (hη s).1]; exact (hη s).2)
    (fun w hw => hηsupp w hw.le)
  have hEq : (fun p : ℝ × ℝ => deriv (F p.1) p.2) =
      fun p => (U p+X p-Y p)/(1-κ) := by
    funext p
    have hh := (compensated_weight_derivative μ H l b A η W κ hHmeas
      hld.continuous.measurable hAd.continuous.measurable hηd.continuous hW hdom p.1 p.2).deriv
    change deriv (compensatedWeight μ H l b A η κ p.1) p.2 = _
    rw [hh]
    dsimp only [U,X,Y,m,bmass]
    ring
  have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
  have hρ : ‖ρ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  have hU : ContDiff ℝ 8 U := hHd.comp π.contDiff
  have hX : ContDiff ℝ 8 X := by dsimp [X]; fun_prop
  have hY : ContDiff ℝ 8 Y := by dsimp [Y]; fun_prop
  let Q := Real.exp (-(lo/10)*t^2)
  have hQ : 0 ≤ Q := (Real.exp_pos _).le
  have hUb : ‖iteratedFDeriv ℝ i U (t,w)‖ ≤ Kbase * Q := by
    refine (profile_lift_jet_bound H π hπ i (hHd.of_le (by exact_mod_cast hi)) (t,w)).trans ?_
    change ‖iteratedFDeriv ℝ i H t‖ ≤ _
    refine (compact_mixture_jets lo upper d a κ v hlo hlower hdh ha ha₁ hκ hκ₁ hv i t).trans ?_
    have hA₀ : 1 ≤ (1+8*upper)*(1+|t|) := by nlinarith [mul_nonneg hhi.le (abs_nonneg t)]
    have he : 1+8*upper*(1+|t|) ≤ (1+8*upper)*(1+|t|) := by linarith [abs_nonneg t]
    have hp := (pow_le_pow_left₀ (by positivity : 0 ≤ 1+8*upper*(1+|t|)) he i).trans (pow_le_pow_right₀ hA₀ hi)
    rw [mul_pow] at hp
    have hfac : (i.factorial : ℝ) ≤ ((8:ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
    calc
      _ ≤ 3*((8:ℕ).factorial : ℝ)*Real.exp (-(lo/5)*t^2)*((1+8*upper)^8*(1+|t|)^8) := by gcongr
      _ = T*((1+|t|)^8*Real.exp (-(lo/5)*t^2+0*(1+|t|))) := by dsimp [T]; rw [zero_mul,add_zero]; ring
      _ ≤ Kbase*Q := by
        have h := gaussian_absorbs_polynomial_exp (lo/5) 0 t (by positivity) 8
        simp only [zero_mul, add_zero, one_pow] at h
        have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ T by dsimp [T]; positivity)
        rw [show lo/5/2 = lo/10 by ring] at hh
        simpa only [Kbase,Q,zero_mul,add_zero,mul_assoc] using hh
  have hXb : ‖iteratedFDeriv ℝ i X (t,w)‖ ≤ Kloc*Q := hLoc d hlower hdh a ha ha₁ v hv i hi t w
  have hYb : ‖iteratedFDeriv ℝ i Y (t,w)‖ ≤ Krem*Q := by
    let f (s : ℝ) := b s/bmass
    have hf : ContDiff ℝ 8 f := hbd.div_const bmass
    refine (product_jet_bound (f ∘ π) (m ∘ ρ) i
      ((hf.of_le (by exact_mod_cast hi)).comp π.contDiff)
      ((hm.of_le (by exact_mod_cast hi)).comp ρ.contDiff) (t,w) (Kb*Q) Km
      (by positivity) ?_ ?_).trans ?_
    · intro j hj
      exact (profile_lift_jet_bound f π hπ j (hf.of_le (by exact_mod_cast hj.trans hi)) (t,w)).trans
        (hBump bmass hmass j (hj.trans hi) t)
    · intro j hj
      exact (profile_lift_jet_bound m ρ hρ j (hm.of_le (by exact_mod_cast hj.trans hi)) (t,w)).trans
        (hMom V hV H hHmeas hH₂ j (hj.trans hi) w)
    · calc
        _ ≤ (2:ℝ)^8*(Kb*Q)*Km := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hi) (by positivity)) hKm
        _ = _ := by dsimp only [Krem]; ring
  rw [hEq]
  have upper' : (i : ℕ∞ω) ≤ 8 := by exact_mod_cast hi
  have hSum : ContDiff ℝ i ((U+X)-Y) := ((hU.add hX).sub hY).of_le upper'
  have hS : ‖iteratedFDeriv ℝ i ((U+X)-Y) (t,w)‖ ≤ (Kbase+Kloc+Krem)*Q := by
    have hUX : ContDiff ℝ i (U+X) := (hU.add hX).of_le upper'
    rw [iteratedFDeriv_sub hUX (hY.of_le upper'),
      iteratedFDeriv_add (hU.of_le upper') (hX.of_le upper'), Pi.sub_apply, Pi.add_apply]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hUb hXb) hYb).trans_eq (by ring))
  let L : ℝ →L[ℝ] ℝ := (1-κ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have heL : (fun p : ℝ × ℝ => (U p + X p - Y p) / (1-κ)) = L ∘ ((U+X)-Y) := by
    funext p
    simp [L,div_eq_mul_inv,mul_comm]
  rw [heL]
  have hL : ‖L‖ ≤ (1-κ)⁻¹ := by
    dsimp only [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκp)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hκp.le) ContinuousLinearMap.norm_id_le
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i ((U+X)-Y) (t,w)‖ :=
      L.norm_iteratedFDeriv_comp_left hSum.contDiffAt le_rfl
    _ ≤ (1-κ)⁻¹*((Kbase+Kloc+Krem)*Q) :=
      mul_le_mul hL hS (norm_nonneg _) (inv_nonneg.mpr hκp.le)
    _ = _ := by dsimp only [K,Q]; ring

end
end Window.Pairs
