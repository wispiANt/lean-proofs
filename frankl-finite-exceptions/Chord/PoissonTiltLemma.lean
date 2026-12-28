module

public import Chord.PoissonTiltWeighted
public import Chord.PoissonCrossingTilt
public import Chord.TiltStrictIntegral

@[expose] public section

/-! The strict Poisson tilt-integral comparisons for the rescaled
intensity, with no finite-total-intensity hypothesis. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Chord

set_option maxHeartbeats 350000 in
theorem poisson_tilt_J_strict {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1)
    (hP : PoissonSum P 1 ν id) {b L : ℝ} (hL : 0 < L)
    (hcontact : ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w)
    (hn : ¬ ∀ᵐ w ∂ν, w = 1) (hV : 0 < ∫ w, w^2 ∂ν)
    (hδ₀ : b < ∫ w, w ∂ν) (hp₀ : 0 < P.real (Iic b)) (hp₁ : P.real (Iic b) < 1) :
    let δ := (∫ w, w ∂ν)-b
    let V := ∫ w, w^2 ∂ν
    let p := P.real (Iic b)
    p/L < (∫ s in Ioi 0, poissonJIntegrand δ V s) ∧
      (δ ≤ 1 → (∫ s in Ioi 0, poissonJIntegrand δ V (-s)) < (1-p)/L) := by
  intro δ V p
  let M := poissonCenteredExponent ν
  let K := poissonTiltPrimitive P ν b L
  let C := poissonCrossingMGF P ν b
  let q := poissonTiltCutoff P b
  let F (s : ℝ) := Real.exp (-δ*s-M s)*C s/L
  let H := poissonAuxiliaryIntegrand P ν b L δ
  let G := poissonJIntegrand δ V
  have hCc := continuous_poissonCrossingMGF (P := P) hν hs b
  have hFc : Continuous F := by
    have hMc : Continuous M :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_poissonCenteredExponent hν hs s).continuousAt
    exact ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub hMc)).mul hCc).div_const L
  have hHc := continuous_poissonAuxiliaryIntegrand (P := P) hν hs b L δ
  have hGc := continuous_poissonJIntegrand δ V
  have hCp (s : ℝ) : 0 < C s := by
    let N := poissonCrossing P ν b
    have hN : N ≠ 0 := by
      have h := poissonCrossing_mass_of_contact hν (hs.mono fun _ h => h.1.le) hcontact
      intro he
      change N.real univ = L*V at h
      rw [he] at h
      exact (mul_pos hL hV).ne' (by simpa [measureReal_def] using h.symm)
    exact mgf_pos' hN (poissonCrossing_exp_integrable hν hs b s)
  have hstrict := poissonTiltPrimitive_compare hν hs hL hcontact hn
  have hFH (s : ℝ) (hh : 0 < s) : F s < H s := by
    apply div_lt_div_of_pos_right _ hL
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
      (sub_lt_sub_left (hstrict.1 s hh).1 _)) (hCp s)
  have hHF (s : ℝ) (hh : s < 0) : H s < F s := by
    apply div_lt_div_of_pos_right _ hL
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
      (sub_lt_sub_left (hstrict.2 s hh).1 _)) (hCp s)
  have hδ : 0 < δ := sub_pos.mpr hδ₀
  have hcmp := poissonAuxiliaryIntegrand_comparisons hν hs hL hcontact hn hδ.le
  have hq (s : ℝ) : HasDerivAt q (-(L*F s)) s := by
    have h := hasDerivAt_poissonTiltCutoff_crossing (show (0 : ℝ) ≤ 1 by norm_num) hν hs hP b s
    have he : -δ*s-M s = s*b-(∫ w, Real.exp (s*w)-1 ∂ν) := by
      dsimp only [δ,M,poissonCenteredExponent]
      ring
    dsimp only [F]
    rw [he,mul_div_cancel₀ _ hL.ne']
    simpa only [one_mul,C,poissonCrossingMGF,q] using h
  have hq0 : q 0 = p := by
    change poissonTiltCutoff P b 0 = p
    rw [poissonTiltCutoff_eq]
    exact tiltedProbability_zero P id (Iic b)
  obtain ⟨hqNeg,hqPos⟩ := poissonTiltCutoff_limits (show (0 : ℝ) ≤ 1 by norm_num) hν hs hP b hp₀ hp₁
  let qPos (s : ℝ) := -q s/L
  have hqPosd (s : ℝ) : HasDerivAt qPos (F s) s := by
    have h := ((hq s).neg).div_const L
    simpa only [qPos,Pi.neg_apply,neg_neg,mul_div_cancel_left₀ _ hL.ne'] using h
  have hrPos (s : ℝ) : (∫ t in 0..s, F t) = qPos s-qPos 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hqPosd t) (hFc.intervalIntegrable 0 s)
  have hlimPos : Tendsto (fun s => ∫ t in 0..s, F t) atTop (𝓝 (p/L)) := by
    simp_rw [hrPos]
    simpa only [qPos,hq0,neg_zero,zero_div,zero_sub,neg_div,neg_neg] using
      ((hqPos.neg.div_const L).sub_const (qPos 0))
  constructor
  · exact halfline_lt_of_finite_upper hFc hHc hFH hcmp.1 hlimPos
      (integrableOn_poissonJIntegrand_pos hδ hV)
  · intro hδ₁
    let qNeg (s : ℝ) := q (-s)/L
    have hqNegd (s : ℝ) : HasDerivAt qNeg (F (-s)) s := by
      have h := (((hq (-s)).comp s (hasDerivAt_id s).neg).div_const L)
      simpa only [qNeg,Function.comp_apply,id_eq,mul_neg,mul_one,neg_neg,
        mul_div_cancel_left₀ _ hL.ne'] using h
    have hrNeg (s : ℝ) : (∫ t in 0..s, F (-t)) = qNeg s-qNeg 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hqNegd t)
        ((hFc.comp continuous_neg).intervalIntegrable 0 s)
    have hlimNeg : Tendsto (fun s => ∫ t in 0..s, F (-t)) atTop (𝓝 ((1-p)/L)) := by
      have h := (hqNeg.comp tendsto_neg_atTop_atBot).div_const L
      simp_rw [hrNeg]
      simpa only [qNeg,Function.comp_def,neg_zero,hq0,← sub_div] using h.sub_const (qNeg 0)
    exact halfline_lt_of_finite_lower (hFc.comp continuous_neg) (hHc.comp continuous_neg)
      (fun s hh => hHF _ (neg_lt_zero.mpr hh)) (hcmp.2 hδ₁) hlimNeg
      (integrableOn_poissonJIntegrand_neg hδ₁ hV)

end Chord
