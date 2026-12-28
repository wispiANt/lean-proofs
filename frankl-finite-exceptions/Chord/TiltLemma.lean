module

public import Chord.QuotaMoment
public import Chord.TiltCenteredDerivative
public import Chord.TiltLimit
public import Chord.TiltPrimitive
public import Chord.TiltIntegralOrigin
public import Chord.TiltStrictIntegral
public import Chord.TiltJIntegrable
public import Chord.TiltPower

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace Chord

theorem iid_tilt_J_strict {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) {b m L : ℝ} (hm : (∫ y, y ∂μ) = m)
    (hm₀ : 0 < m) (hm₁ : m < 1) (hb : b < (n+1 : ℕ)*m)
    (hp₀ : 0 < iidLowerTail (n+1) μ b) (hp₁ : iidLowerTail (n+1) μ b < 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    let d := n+1
    let δ := (d : ℝ)*m-b
    let v := ∫ y, (y-m)^2 ∂μ
    (iidLowerTail d μ b/L <
      ∫ t in Ioi 0, (d : ℝ)*v*Real.exp ((1-m-δ)*t)/(1+v*AnalyticKernel.g m t)^(d+1)) ∧
    (δ ≤ 1 → (∫ t in Ioi 0, (d : ℝ)*v*Real.exp ((m+δ-1)*t)/
      (1+v*AnalyticKernel.g m (-t))^(d+1)) < (1-iidLowerTail d μ b)/L) := by
  let d := n+1
  let δ := (d : ℝ)*m-b
  let p := iidLowerTail d μ b
  let v := ∫ y, (y-m)^2 ∂μ
  let ρ := iidSumLaw n μ
  let P := Measure.pi (fun _ : Fin d => μ)
  let S (y : Fin d → ℝ) := ∑ j, y j
  let A := {y | S y ≤ b}
  let Q := crossingMeasure μ ρ b
  let C := mgf (crossingCoordinate b m) Q
  let M := mgf (fun y => y-m) μ
  let K := tiltPrimitive μ ρ b m L
  let U (s : ℝ) := 1+v*AnalyticKernel.g m s
  let F (s : ℝ) := (d : ℝ)*Real.exp (-δ*s)*C s/(M s)^(d+1)/L
  let H (s : ℝ) := (d : ℝ)*Real.exp (-δ*s)*C s/(K s)^(d+1)/L
  let G (s : ℝ) := (d : ℝ)*v*Real.exp ((1-m-δ)*s)/(U s)^(d+1)
  have hδ : 0 < δ := sub_pos.mpr hb
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  obtain ⟨hL, hv⟩ := quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact
  have hnon : ¬ ∀ᵐ y ∂μ, y = m := by
    intro he
    have hz : (fun y => (y-m)^2) =ᵐ[μ] fun _ => (0 : ℝ) :=
      he.mono fun y hy => by simp [hy]
    exact hv.ne' (by rw [integral_congr_ae hz, integral_zero])
  have hQ : Q ≠ 0 := by
    have hmass : Q.real univ = L*v := crossing_measure_mass μ hμ hm hcontact
    intro he
    rw [he, measureReal_zero] at hmass
    exact (mul_pos hL hv).ne' hmass.symm
  have hBC : ∀ᵐ q ∂Q, |crossingCoordinate b m q| ≤ 1+|m| := by
    filter_upwards [ae_crossingCoordinate_mem μ ρ hμ b m] with q hq
    exact abs_le.mpr ⟨by linarith only [hq.1, le_abs_self m],
      by linarith only [hq.2, neg_abs_le m]⟩
  have hCmeas := (measurable_crossingCoordinate b m).aemeasurable (μ := Q)
  have hCp (s : ℝ) : 0 < C s := mgf_pos' hQ (integrable_exp_of_ae_bounded hCmeas hBC s)
  have hCc : Continuous C := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_mgf_of_ae_bounded hCmeas hBC s).continuousAt
  have hBM : ∀ᵐ y ∂μ, |y-m| ≤ 1+|m| := by
    filter_upwards [hμ] with y hy
    exact abs_le.mpr ⟨by linarith only [hy.1, le_abs_self m],
      by linarith only [hy.2, neg_abs_le m]⟩
  have hMmeas : AEMeasurable (fun y : ℝ => y-m) μ := (by fun_prop : Measurable _).aemeasurable
  have hMp (s : ℝ) : 0 < M s := mgf_pos (integrable_exp_of_ae_bounded hMmeas hBM s)
  have hMc : Continuous M := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_mgf_of_ae_bounded hMmeas hBM s).continuousAt
  have hKp (s : ℝ) : 0 < K s := zero_lt_one.trans_le (tiltPrimitive_ge_one μ ρ hμ hL s)
  have hKd (s : ℝ) := hasDerivAt_tiltPrimitive μ ρ hμ b m L s
  have hKc : Continuous K := continuous_iff_continuousAt.mpr fun s => (hKd s).continuousAt
  have hUp (s : ℝ) : 0 < U s := by
    by_cases hs : s = 0
    · simp [U, hs, AnalyticKernel.g]
    · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv.le (AnalyticKernel.g_pos m hs).le)
  have hUd (s : ℝ) : HasDerivAt U (v*((1-Real.exp (-s))*Real.exp ((1-m)*s))) s := by
    have h := ((AnalyticKernel.hasDerivAt_g m s).const_mul v).const_add 1
    have he : AnalyticKernel.integrand m s = (1-Real.exp (-s))*Real.exp ((1-m)*s) := by
      rw [AnalyticKernel.integrand, mul_sub, sub_mul, one_mul, mul_one, ← Real.exp_add, ← Real.exp_add]
      rw [show -m*s+s = (1-m)*s by ring, show -s+(1-m)*s = -m*s by ring]
    rwa [he] at h
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun s => (hUd s).continuousAt
  have hn : Continuous (fun s : ℝ => (d : ℝ)*Real.exp (-δ*s)*C s) :=
    (continuous_const.mul (by fun_prop : Continuous (fun s : ℝ => Real.exp (-δ*s)))).mul hCc
  have hF : Continuous F := (hn.div (hMc.pow _) (fun s => pow_ne_zero _ (hMp s).ne')).div_const _
  have hH : Continuous H := (hn.div (hKc.pow _) (fun s => pow_ne_zero _ (hKp s).ne')).div_const _
  have hG : Continuous G :=
    (by fun_prop : Continuous (fun s : ℝ => (d : ℝ)*v*Real.exp ((1-m-δ)*s))).div
      (hUc.pow _) (fun s => pow_ne_zero _ (hUp s).ne')
  have hFH (s : ℝ) (hs : 0 < s) : F s < H s := by
    have h := (tiltPrimitive_compare_strict μ hμ hm hcontact hL hnon hnBern).1 s hs
    apply div_lt_div_of_pos_right _ hL
    exact div_lt_div_of_pos_left (mul_pos (mul_pos hd (Real.exp_pos _)) (hCp s)) (pow_pos (hKp s) _)
      (pow_lt_pow_left₀ h (hKp s).le (by omega))
  let k (s : ℝ) := (d : ℝ)*((1-Real.exp (-s))*C s/L)/(K s)^(d+1)
  let u (s : ℝ) := (d : ℝ)*(v*((1-Real.exp (-s))*Real.exp ((1-m)*s)))/(U s)^(d+1)
  have hk (s : ℝ) : HasDerivAt (powerDeficit d K) (k s) s :=
    hasDerivAt_powerDeficit (hKd s) (hKp s)
  have hu (s : ℝ) : HasDerivAt (powerDeficit d U) (u s) s :=
    hasDerivAt_powerDeficit (hUd s) (hUp s)
  have hkc : Continuous k := by
    dsimp [k]
    apply Continuous.div _ (hKc.pow _) (fun s => pow_ne_zero _ (hKp s).ne')
    exact continuous_const.mul (((continuous_const.sub (Real.continuous_exp.comp
      continuous_neg)).mul hCc).div_const _)
  have huc : Continuous u := by
    dsimp [u]
    apply Continuous.div _ (hUc.pow _) (fun s => pow_ne_zero _ (hUp s).ne')
    fun_prop
  have hK₀ : K 0 = 1 := tiltPrimitive_zero μ ρ b m L
  have hU₀ : U 0 = 1 := by simp [U, AnalyticKernel.g]
  have hKU (s : ℝ) (hs : 0 ≤ s) : powerDeficit d K s ≤ powerDeficit d U s := by
    have h := (tiltPrimitive_compare μ hμ hm hcontact hL).1 s hs
    exact sub_le_sub_left (inv_anti₀ (pow_pos (hKp s) _) (pow_le_pow_left₀ (hKp s).le h.2 _)) 1
  have heH (s : ℝ) (hs : 0 < s) : H s = tiltWeight (1-δ) s*k s := by
    rw [tiltWeight_positive_side hs]
    have hden : 0 < 1-Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
    dsimp [H, k]
    field_simp
  have heG (s : ℝ) (hs : 0 < s) : G s = tiltWeight (1-δ) s*u s := by
    rw [tiltWeight_positive_side hs]
    have hden : 0 < 1-Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
    dsimp [G, u]
    rw [show (1-m-δ)*s = -δ*s+(1-m)*s by ring, Real.exp_add]
    field_simp
  have hHG (s : ℝ) (hs : 0 < s) : (∫ t in 0..s, H t) ≤ ∫ t in 0..s, G t :=
    weighted_integral_derivative_le_from_zero (show 1-δ ≤ 1 by linarith) hs hk hu hkc huc
      (by simp [powerDeficit, hK₀, hU₀]) (by simp [k, u]) hKU hH hG heH heG
  have hpA : P.real A = p := (iidLowerTail_eq d μ b).symm
  have hS : ∀ᵐ y ∂P, |S y| ≤ (d : ℝ) :=
    (iidSum_ae_mem μ hμ).mono fun y hy => by
      change |∑ j : Fin d, y j| ≤ (d : ℝ)
      rw [abs_of_nonneg hy.1]
      exact hy.2
  let q (s : ℝ) := -tiltedProbability P S A s/L
  have hq (s : ℝ) : HasDerivAt q (F s) s := by
    have h := (hasDerivAt_iid_tilt_centered (n := n) μ hμ s b m).neg.div_const L
    convert h using 1
    simp only [F, neg_div, neg_neg]
    rfl
  have hq₀ : q 0 = -p/L := by
    change -tiltedProbability P S A 0/L = -p/L
    rw [tiltedProbability_zero, hpA]
  have hqInfinity : Tendsto q atTop (𝓝 0) := by
    have h := tiltedProbability_tendsto_atTop (measurable_iidSum d) hS (show P.real A < 1 from hpA ▸ hp₁)
    simpa [q] using h.neg.div_const L
  have hlim : Tendsto (fun s => ∫ t in 0..s, F t) atTop (𝓝 (p/L)) := by
    have he (s : ℝ) : (∫ t in 0..s, F t) = q s-q 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hq t) (hF.intervalIntegrable 0 s)
    simp_rw [he, hq₀]
    simpa only [zero_sub, neg_div, neg_neg] using hqInfinity.sub_const (-p/L)
  have hGi : IntegrableOn G (Ioi 0) := by
    have hγ : 1-m-δ < ((d+1 : ℕ) : ℝ)*(1-m) := by
      push_cast
      nlinarith only [hδ, mul_pos hd (sub_pos.mpr hm₁)]
    have h := integrableOn_halfKernel_power (d := d+1) (sub_nonneg.mpr hm₁.le) hv hγ
    simp only [halfKernel_eq_g_pos] at h
    simpa only [G, U, v, IntegrableOn, mul_div_assoc, mul_assoc] using h.const_mul (d : ℝ)
  constructor
  · exact halfline_lt_of_finite_upper hF hH hFH hHG hlim hGi
  · intro hδ₁
    let Fn (s : ℝ) := F (-s)
    let Hn (s : ℝ) := H (-s)
    let Gn (s : ℝ) := G (-s)
    have hFn : Continuous Fn := hF.comp continuous_neg
    have hHn : Continuous Hn := hH.comp continuous_neg
    have hGn : Continuous Gn := hG.comp continuous_neg
    have hHF (s : ℝ) (hs : 0 < s) : Hn s < Fn s := by
      have h := (tiltPrimitive_compare_strict μ hμ hm hcontact hL hnon hnBern).2 (-s)
        (neg_lt_zero.mpr hs)
      apply div_lt_div_of_pos_right _ hL
      exact div_lt_div_of_pos_left (mul_pos (mul_pos hd (Real.exp_pos _)) (hCp (-s))) (pow_pos (hMp (-s)) _)
        (pow_lt_pow_left₀ h (hMp (-s)).le (by omega))
    let k₀ (s : ℝ) := powerDeficit d K (-s)
    let u₀ (s : ℝ) := powerDeficit d U (-s)
    let kn (s : ℝ) := -k (-s)
    let un (s : ℝ) := -u (-s)
    have hkn (s : ℝ) : HasDerivAt k₀ (kn s) s := by
      simpa only [k₀, kn, Function.comp_def, mul_neg_one] using (hk (-s)).comp s (hasDerivAt_neg s)
    have hun (s : ℝ) : HasDerivAt u₀ (un s) s := by
      simpa only [u₀, un, Function.comp_def, mul_neg_one] using (hu (-s)).comp s (hasDerivAt_neg s)
    have hknc : Continuous kn := (hkc.comp continuous_neg).neg
    have hunc : Continuous un := (huc.comp continuous_neg).neg
    have hUK (s : ℝ) (hs : 0 ≤ s) : u₀ s ≤ k₀ s := by
      have h := (tiltPrimitive_compare μ hμ hm hcontact hL).2 (-s) (neg_nonpos.mpr hs)
      exact sub_le_sub_left (inv_anti₀ (pow_pos (hUp (-s)) _)
        (pow_le_pow_left₀ (hUp (-s)).le h.2 _)) 1
    have heHn (s : ℝ) (hs : 0 < s) : Hn s = tiltWeight δ s*kn s := by
      have hden : 0 < Real.exp s-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
      dsimp [Hn, H, kn, k, tiltWeight]
      rw [neg_neg, show -δ * -s = δ*s by ring]
      field_simp
      ring
    have heGn (s : ℝ) (hs : 0 < s) : Gn s = tiltWeight δ s*un s := by
      have hden : 0 < Real.exp s-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
      dsimp [Gn, G, un, u, tiltWeight]
      rw [neg_neg, show (1-m-δ)*(-s) = δ*s+(1-m)*(-s) by ring, Real.exp_add]
      field_simp
      ring
    have hGH (s : ℝ) (hs : 0 < s) : (∫ t in 0..s, Gn t) ≤ ∫ t in 0..s, Hn t :=
      weighted_integral_derivative_le_from_zero hδ₁ hs hun hkn hunc hknc
        (by simp [u₀, k₀, powerDeficit, hK₀, hU₀]) (by simp [kn, un, k, u]) hUK hGn hHn heGn heHn
    let qn (s : ℝ) := tiltedProbability P S A (-s)/L
    have hqalt (s : ℝ) : HasDerivAt (fun x => tiltedProbability P S A x/L) (-F s) s := by
      have h := (hasDerivAt_iid_tilt_centered (n := n) μ hμ s b m).div_const L
      convert h using 1
      simp only [F, neg_div]
      rfl
    have hqn (s : ℝ) : HasDerivAt qn (Fn s) s := by
      simpa only [Fn, qn, Function.comp_def, neg_neg, mul_neg_one] using
        (hqalt (-s)).comp s (hasDerivAt_neg s)
    have hqn₀ : qn 0 = p/L := by
      change tiltedProbability P S A (-0)/L = p/L
      rw [neg_zero, tiltedProbability_zero, hpA]
    have hqnInfinity : Tendsto qn atTop (𝓝 (1/L)) := by
      have h := tiltedProbability_tendsto_atBot (measurable_iidSum d) hS
        (show 0 < P.real A from hpA ▸ hp₀)
      have h' := h.comp (tendsto_neg_atTop_atBot : Tendsto (fun t : ℝ => -t) atTop atBot)
      simpa only [qn, Function.comp_def] using h'.div_const L
    have hlimn : Tendsto (fun s => ∫ t in 0..s, Fn t) atTop (𝓝 ((1-p)/L)) := by
      have he (s : ℝ) : (∫ t in 0..s, Fn t) = qn s-qn 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hqn t) (hFn.intervalIntegrable 0 s)
      simp_rw [he, hqn₀]
      rw [sub_div]
      exact hqnInfinity.sub_const (p/L)
    have hGni : IntegrableOn Gn (Ioi 0) := by
      have hγ : m+δ-1 < ((d+1 : ℕ) : ℝ)*m := by
        push_cast
        nlinarith only [hδ₁, mul_pos hd hm₀]
      have h := integrableOn_halfKernel_power (d := d+1) hm₀.le hv hγ
      simp only [halfKernel_eq_g_neg] at h
      have he (s : ℝ) : (1-m-δ)*(-s) = (m+δ-1)*s := by ring
      simpa only [Gn, G, U, v, he, IntegrableOn, mul_div_assoc, mul_assoc] using h.const_mul (d : ℝ)
    have he := halfline_lt_of_finite_lower hFn hHn hHF hGH hlimn hGni
    simpa only [Gn, G, U, show ∀ s : ℝ, (1-m-δ)*(-s) = (m+δ-1)*s by intro s; ring] using he

end Chord
