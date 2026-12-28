module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Joined.CompactProfileJets
public import Joined.ContrastMomentDerivatives
public import Joined.ProductJetBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology ContDiff

namespace Window.Pairs
noncomputable section

/-- The smooth compensator derivative in §32.3 has fixed jet bounds
on the full sum axis, uniformly over the bounded variance interval. -/
theorem contrast_correction_jet_bound
    (l A η : ℝ → ℝ) (C BH Vmax : ℝ)
    (hC : 0 ≤ C) (hBH : 0 ≤ BH)
    (hlm : Measurable l) (hAm : Measurable A)
    (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1)
    (hA : ∀ t, |A t| ≤ C*(1+|t|))
    (hη : ContDiff ℝ 8 η) (hηzero : ∀ w, 2 ≤ |w| → η w = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : ℝ≥0), (v : ℝ) ≤ Vmax → ∀ H : ℝ → ℝ,
      Measurable H → (∀ t, 0 ≤ H t ∧ H t ≤ BH) →
      ∀ i ≤ 8, ∀ w, ‖iteratedFDeriv ℝ i
        (fun u => ∫ t, l t*H t*(η u*(Real.exp (A t*u)-1)) ∂gaussianReal 0 v) w‖ ≤ K := by
  obtain ⟨E,hE,hηj⟩ := compact_profile_jet_bound η 8 hη 2 0 (by norm_num)
    (fun w hw => hηzero w hw.le)
  let B := BH * ((8 : ℕ).factorial : ℝ) * Real.exp (3*C) *
    (2 * Real.exp (Vmax*(3*C)^2/2))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(2:ℝ)^8 * E*(2*B), by positivity, ?_⟩
  intro v hv H hHm hH i hi w
  let μ := gaussianReal 0 v
  let I (u : ℝ) := ∫ t, (l t*H t) * Real.exp (u*A t) ∂μ
  let M (u : ℝ) := ∫ t, l t*H t*(η u*(Real.exp (A t*u)-1)) ∂μ
  let Z (u : ℝ) := I u-I 0
  have He (t : ℝ) : (Real.toNNReal (l t*H t) : ℝ) = l t*H t :=
    Real.coe_toNNReal _ (mul_nonneg (hl t).1 (hH t).1)
  let Q (t : ℝ) : ℝ≥0 := Real.toNNReal (l t*H t)
  let ν := μ.withDensity (fun t => (Q t : ℝ≥0∞))
  obtain ⟨hset,hI⟩ := contrast_weighted_exp_law v H l A C BH hC hBH hHm hlm hAm hH hl hA
  have hIm (u : ℝ) : Integrable (fun t => l t*H t*Real.exp (u*A t)) μ := by
    have hh : u ∈ integrableExpSet A ν := by rw [hset]; trivial
    have hQ : Measurable Q := (hlm.mul hHm).real_toNNReal
    have h := (integrable_withDensity_iff_integrable_smul hQ).mp hh
    simpa only [NNReal.smul_def, smul_eq_mul, Q, He] using h
  have hIzero : (∫ t, l t*H t ∂μ) = I 0 := by simp [I]
  have hI0 : Integrable (fun t => l t*H t) μ := by simpa using hIm 0
  have hM : M = fun u => η u*Z u := by
    funext u
    dsimp only [M,Z]
    rw [← hIzero]
    change _ = η u*((∫ t, l t*H t*Real.exp (u*A t) ∂μ) - ∫ t, l t*H t ∂μ)
    rw [← integral_sub (hIm u) hI0, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [mul_comm (A t) u]
    ring
  have hId : ContDiff ℝ 8 I := by
    change mgf A ν = I at hI
    rw [← hI]
    exact (show AnalyticOnNhd ℝ (mgf A ν) Set.univ from fun u _ =>
      analyticAt_mgf (by rw [hset]; simp)).contDiff
  have hZd : ContDiff ℝ 8 Z := hId.sub contDiff_const
  have hIj (j : ℕ) (hj : j ≤ 8) (t : ℝ) (ht : |t| ≤ 2) : ‖iteratedFDeriv ℝ j I t‖ ≤ B := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine (contrast_weighted_exp_derivatives v H l A C BH hC hBH hHm hlm hAm hH hl hA t ht j).trans ?_
    have hfac : (j.factorial : ℝ) ≤ ((8 : ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
    dsimp only [B]
    gcongr
  by_cases hw : |w| ≤ 2
  · have hZj (j : ℕ) (hj : j ≤ 8) : ‖iteratedFDeriv ℝ j Z w‖ ≤ 2*B := by
      change ‖iteratedFDeriv ℝ j (I-fun _ => I 0) w‖ ≤ _
      rw [iteratedFDeriv_sub (hId.of_le (by exact_mod_cast hj)) contDiff_const, Pi.sub_apply]
      have hh : ‖iteratedFDeriv ℝ j (fun _ : ℝ => I 0) w‖ ≤ B := by
        rcases j with _ | j
        · simpa only [norm_iteratedFDeriv_zero] using hIj 0 (by omega) 0 (by norm_num)
        · simp [iteratedFDeriv_succ_const,hB]
      exact (norm_sub_le _ _).trans ((add_le_add (hIj j hj w hw) hh).trans_eq (by ring))
    change ‖iteratedFDeriv ℝ i M w‖ ≤ _
    rw [hM]
    refine (product_jet_bound η Z i (hη.of_le (by exact_mod_cast hi))
      (hZd.of_le (by exact_mod_cast hi)) w E (2*B) hE
      (fun j hj => hηj j (hj.trans hi) w) (fun j hj => hZj j (hj.trans hi))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) hE) (by positivity)
  · have ho : IsOpen {u : ℝ | 2 < |u|} := isOpen_lt continuous_const continuous_abs
    have he : M =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
      filter_upwards [ho.mem_nhds (lt_of_not_ge hw)] with u hu
      have hu' : 2 ≤ |u| := (show 2 < |u| from hu).le
      simp [hM,hηzero u hu']
    change ‖iteratedFDeriv ℝ i M w‖ ≤ _
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    cases i <;> simp [norm_iteratedFDeriv_zero, iteratedFDeriv_succ_const] <;> positivity

end
end Window.Pairs
