module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.PriceCharacteristicGap
public import Joined.PriceLocalPower
public import Joined.PriceSumDensity

@[expose] public section

/-! The density of a large spherical sum is bounded above uniformly,
and is bounded below at zero on the same scale. -/

open Set Filter MeasureTheory ProbabilityTheory Metric FourierTransform
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section

namespace Diffuse

private theorem price_fourier_normalized_gap {n : ℕ} (μ : Measure (Vec n)) (c : ℝ) (hc : 0 ≤ c)
    (hGap : ∀ t, ‖charFun μ t‖^2 ≤ 1-c*min 1 ‖t‖^2) :
    ∀ t, ‖priceFourierCharacteristic μ t‖^2 ≤ 1-c*min 1 ‖t‖^2 := by
  intro t
  apply (hGap _).trans
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hc
  apply pow_le_pow_left₀ (le_min zero_le_one (norm_nonneg _))
  apply min_le_min le_rfl
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg Real.pi_pos.le]
  have h : 1 ≤ |(2:ℝ)| * Real.pi := by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; nlinarith [Real.pi_gt_three]
  exact le_mul_of_one_le_left (norm_nonneg _) h

private theorem price_scale_exponential_tendsto (n : ℕ) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun m : ℕ => Real.exp (-(c*((m-4:ℕ):ℝ)/2))*(Real.sqrt (m:ℝ))^n) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n:ℝ)/2) (c/2)
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ht.const_mul (Real.exp (2*c))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (4:ℕ)] with m hm
  simp only [Function.comp_apply,Nat.cast_sub hm,Nat.cast_ofNat]
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (Nat.cast_nonneg m),mul_comm (1/2:ℝ),
    show ((n:ℝ))*(1/2) = (n:ℝ)/2 by ring]
  rw [show -(c*((m:ℝ)-4)/2) = 2*c-(c/2)*m by ring,Real.exp_sub]
  simp only [div_eq_mul_inv,← Real.exp_neg,neg_mul]
  ring

private theorem price_gaussian_tail_limit (n : ℕ) (G : Vec n → ℝ) (hG : Integrable G) :
    Tendsto (fun m : ℕ => ∫ x in (ball (0 : Vec n) (m:ℝ))ᶜ, G x) atTop (𝓝 0) := by
  let B (m : ℕ) := (ball (0:Vec n) (m:ℝ))ᶜ
  have hAnti : Antitone B := fun i j hij => compl_subset_compl.mpr (ball_subset_ball (by exact_mod_cast hij))
  have hMeas (m : ℕ) : MeasurableSet (B m) := measurableSet_ball.compl
  have hB : (⋂ m, B m) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
    exact (Set.mem_iInter.mp hx m) (by rwa [mem_ball,dist_zero_right])
  have h := tendsto_setIntegral_of_antitone hMeas hAnti
    (⟨0, hG.integrableOn⟩ : ∃ i, IntegrableOn G (B i))
  simpa only [hB,setIntegral_empty] using h

set_option maxHeartbeats 1500000 in
theorem price_uniform_local_limit (n : ℕ) (hn : 2 ≤ n) (H : ℝ) (hH : 0 ≤ H) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∃ N : ℕ, 4 ≤ N ∧ ∀ (μ : Measure (Vec (n+1))) [IsProbabilityMeasure μ],
      μ ≤ ENNReal.ofReal H • priceSphereLaw (n+1) →
      (∫ x, x ∂μ) = 0 →
      ∀ m ≥ N, ∃ f : Vec (n+1) → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f ∧
        priceSampleSum μ m = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        (∀ x, f x ≤ hi/(Real.sqrt (m:ℝ))^(n+1)) ∧
        lo/(Real.sqrt (m:ℝ))^(n+1) ≤ f 0 := by
  obtain ⟨c,hc,hc₁,hGap⟩ := price_sphere_characteristic_gap n hn H hH
  let G (x : Vec (n+1)) := Real.exp (-(c/2)*‖x‖^2)
  have hG : Integrable G := by
    have hc' : 0 < c/2 := by positivity
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (by simpa only [Complex.ofReal_re] using hc' : 0 < (↑(c/2) : ℂ).re)
      (0:ℂ) (0:Vec (n+1))).norm
    simpa only [G,inner_zero_right,zero_mul,add_zero,Complex.norm_exp,
      ← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re] using h
  let W := (volume : Measure (Vec (n+1))).real (ball 0 1)
  have hW : 0 < W := ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨0,mem_ball_self one_pos⟩).ne'
    measure_ball_lt_top.ne
  let k := 2*Real.pi
  have hk : 0 < k := by unfold k; positivity
  let L := W*Real.exp (-(k^2/2))
  have hL : 0 < L := mul_pos hW (Real.exp_pos _)
  let U := ∫ t, G t
  have hU : 0 ≤ U := integral_nonneg fun _ => Real.exp_nonneg _
  let K₄ := H^4*∫ x : Vec (n+1), (pricePairProfile n ‖x‖)^2
  have hK₄ : 0 ≤ K₄ := mul_nonneg (pow_nonneg hH _) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨R,hR,hTail⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((price_gaussian_tail_limit _ G hG).eventually (gt_mem_nhds (by positivity : 0 < L/6)))).exists
  let S := ball (0:Vec (n+1)) (R:ℝ)
  let K := k*(R:ℝ)
  let V := (volume : Measure (Vec (n+1))).real S
  let err (m : ℕ) := (K^3*Real.exp K/Real.sqrt (m:ℝ)+K^4/(m:ℝ))*V
  have hErr : Tendsto err atTop (𝓝 0) := by
    have hN := tendsto_natCast_atTop_atTop (R := ℝ)
    have h₁ := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)).const_mul (K^3*Real.exp K)
    have h₂ := (tendsto_inv_atTop_zero.comp hN).const_mul (K^4)
    simpa only [err,Function.comp_apply,mul_zero,add_zero,div_eq_mul_inv,zero_mul] using (h₁.add h₂).mul_const V
  have hTail' : Tendsto (fun m : ℕ => (Real.exp (-(c*((m-4:ℕ):ℝ)/2))*
      (Real.sqrt (m:ℝ))^(n+1))*K₄) atTop (𝓝 0) := by
    simpa only [zero_mul] using (price_scale_exponential_tendsto (n+1) c hc).mul_const K₄
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((eventually_ge_atTop (4:ℕ)).and ((eventually_ge_atTop ⌈K^2⌉₊).and
      ((hErr.eventually (gt_mem_nhds (by positivity : 0 < L/6))).and
        (hTail'.eventually (gt_mem_nhds (by positivity : 0 < min 1 (L/6))))))))
  refine ⟨L/2,U+1,by positivity,by linarith only [hU],N,(hN N le_rfl).1,?_⟩
  intro μ _ hμ hMean m hm
  obtain ⟨hm₄,hmK,hErr₀,hTail₀⟩ := hN m hm
  let ψ := priceFourierCharacteristic μ
  let a := priceFourierScale m
  let B := Real.exp (-(c*((m-4:ℕ):ℝ)/2))*(Real.sqrt (m:ℝ))^(n+1)
  let F (t : Vec (n+1)) := (ψ (a • t))^m
  have hB : 0 ≤ B := by unfold B; positivity
  have hS : MeasurableSet S := measurableSet_ball
  have hUni : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 :=
    (Measure.absolutelyContinuous_of_le_smul hμ).ae_le ((priceSphereLaw_ae_unit (Nat.succ_pos n)).mono
      fun _ h => h.le)
  have hψ : Measurable ψ := (continuous_charFun (μ := μ)).measurable.comp (by fun_prop)
  have hGap' := price_fourier_normalized_gap μ c hc.le (hGap μ hμ)
  obtain ⟨hL4,hL4B⟩ := price_fourierCharacteristic_L4 n hn H hH μ hμ
  obtain ⟨hI,hBound⟩ := price_fourier_powers_bound ψ hψ c hc hc₁ hGap' hL4 _ hm₄
  have hPowI : Integrable (fun t => (ψ t)^m) := by
    exact hI.mono' ((hψ.pow_const m).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_pow])
  have hScaleInt (T : Set (Vec (n+1))) (hT : MeasurableSet T) :
      Integrable (fun x => ‖F x‖) ∧ (∫ x in T, ‖F x‖) ≤
        (∫ x in T, G x)+B*(∫ x, ‖ψ x‖^4) := by
    simpa only [F,norm_pow,a,G,B,finrank_euclideanSpace_fin] using
      price_scaled_profile_bound ψ hψ c hc hc₁ hGap' hL4 m hm₄ T hT
  have hF : Integrable F :=
    (hScaleInt Set.univ MeasurableSet.univ).1.mono'
      (((hψ.comp (by fun_prop : Measurable (fun x : Vec (n+1) => a • x))).pow_const m).aestronglyMeasurable)
      (ae_of_all _ fun _ => le_rfl)
  have hTailB : B*(∫ x, ‖ψ x‖^4) < min 1 (L/6) :=
    (mul_le_mul_of_nonneg_left hL4B hB).trans_lt hTail₀
  have hUp : (∫ x, ‖F x‖) ≤ U+1 := by
    have h := (hScaleInt Set.univ MeasurableSet.univ).2
    rw [setIntegral_univ,setIntegral_univ] at h
    exact h.trans (add_le_add_right (hTailB.le.trans (min_le_left _ _)) _)
  have hOut : (∫ x in Sᶜ, ‖F x‖) < L/3 := by
    have h := (hScaleInt Sᶜ hS.compl).2
    linarith only [h,hTail,(hTailB.trans_le (min_le_right _ _))]
  let P (t : Vec (n+1)) := Real.exp (-(priceSecondMoment μ ((-k) • t)/2))
  have hP (t : Vec (n+1)) : 0 ≤ P t := Real.exp_nonneg _
  have hPm : Measurable P := by
    let q (z : Vec (n+1) × Vec (n+1)) := ⟪z.2,(-k) • z.1⟫^2
    have hq : Measurable q := by unfold q; fun_prop
    have hz := hq.stronglyMeasurable.integral_prod_right' (ν := μ)
    exact ((hz.measurable.div_const 2).neg.exp : Measurable P)
  have hPi : IntegrableOn P S := by
    refine (integrableOn_const (C := (1:ℝ)) measure_ball_lt_top.ne).mono'
      hPm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hP x)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)))
  have hInside : (∫ x in S, P x) ≥ L := by
    have hLx (x : Vec (n+1)) (hx : x ∈ ball (0:Vec (n+1)) 1) : Real.exp (-(k^2/2)) ≤ P x := by
      have hQ := (price_charFun_taylor μ hUni hMean ((-k) • x)).2.1
      have hx' : ‖x‖ ≤ 1 := (show ‖x‖ < 1 by simpa only [mem_ball,dist_zero_right] using hx).le
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hk] at hQ
      have ht : priceSecondMoment μ ((-k) • x) ≤ k^2 :=
        hQ.trans (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hk.le hx') 2)
      exact Real.exp_le_exp.mpr (by linarith only [ht])
    have hs : ball (0:Vec (n+1)) 1 ⊆ S := ball_subset_ball (by exact_mod_cast hR)
    have hi : IntegrableOn P S := hPi
    have h := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_ball measure_ball_lt_top.ne
      hLx (hi.mono_set hs)
    exact (by simpa only [L,mul_comm] using h : L ≤ ∫ x in ball (0:Vec (n+1)) 1, P x).trans
      (setIntegral_mono_set hi (ae_of_all _ hP) (ae_of_all _ fun _ hx => hs hx))
  have hErrX (x : Vec (n+1)) (hx : x ∈ S) :
      |(F x).re - P x| ≤ K^3*Real.exp K/Real.sqrt (m:ℝ)+K^4/(m:ℝ) := by
    have ht : ‖(-k) • x‖ ≤ K := by
      rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hk]
      exact mul_le_mul_of_nonneg_left
        ((show ‖x‖ < (R:ℝ) by simpa only [S,mem_ball,dist_zero_right] using hx).le) hk.le
    have hmK' : K^2 ≤ (m:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hmK)
    have h := price_power_gaussian_approximation μ hUni hMean K (by unfold K; positivity)
      m (by omega) hmK' ((-k) • x) ht
    have he : F x = (charFun μ (a • ((-k) • x)))^m := by
      simp only [F,ψ,priceFourierCharacteristic,k,smul_smul]
      rw [mul_comm a,neg_mul]
    rw [he]
    have hh := Complex.abs_re_le_norm ((charFun μ (a • ((-k) • x)))^m-(P x:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    exact hh.trans h
  have hReal : Integrable (fun x => (F x).re) := hF.re
  have hRe : ∫ x in S, (F x).re ≥ L-err m := by
    let e := K^3*Real.exp K/Real.sqrt (m:ℝ)+K^4/(m:ℝ)
    have hi : IntegrableOn (fun x : Vec (n+1) => e) S := integrableOn_const measure_ball_lt_top.ne
    have he : (∫ x in S, P x) ≤ ∫ x in S, (F x).re+e :=
      setIntegral_mono_on hPi (hReal.integrableOn.add hi) hS fun x hx => by
        change P x ≤ (F x).re+e
        have hh := (abs_le.mp (hErrX x hx)).1
        change -e ≤ (F x).re-P x at hh
        linarith only [hh]
    rw [integral_add hReal.integrableOn hi,setIntegral_const,smul_eq_mul] at he
    change (∫ x in S, P x) ≤ (∫ x in S, (F x).re)+V*e at he
    change L-e*V ≤ ∫ x in S, (F x).re
    linarith only [he,hInside,mul_comm e V]
  have hLower : L/2 ≤ (∫ x, F x).re := by
    have hr : (∫ x, F x).re = ∫ x, (F x).re := (integral_re hF).symm
    rw [hr,← integral_add_compl hS hReal]
    have he : (∫ x in Sᶜ, -‖F x‖) ≤ ∫ x in Sᶜ, (F x).re :=
      integral_mono_ae hF.norm.neg.integrableOn hReal.integrableOn
        (ae_of_all _ fun x => (abs_le.mp (Complex.abs_re_le_norm (F x))).1)
    rw [integral_neg] at he
    linarith only [hRe,hErr₀,hOut,he]
  have hμAC : priceSphereSum μ ≪ volume := by
    obtain ⟨f,_,_,he,_,_,_⟩ := price_capped_pair_density n hn H hH μ hμ
    rw [he]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨hCont,hNonneg,hInt,hDen,hMax,hZero⟩ :=
    price_sampleSum_continuous_density μ hμAC m (by omega) hPowI
  let f (x : Vec (n+1)) := (𝓕⁻ (fun t => (ψ t)^m) x).re
  have hs : 0 < (Real.sqrt (m:ℝ))^(n+1) := by positivity
  refine ⟨f,hCont,hNonneg,hInt,hDen,?_ ,?_⟩
  · intro x
    have he : (∫ t, ‖F t‖) =
        (Real.sqrt (m:ℝ))^(n+1)*(∫ t, ‖ψ t‖^m) := by
      simpa only [F,a,priceFourierScale,norm_pow,finrank_euclideanSpace_fin,smul_eq_mul] using
        (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec (n+1)))
          (fun t => ‖ψ t‖^m) (R := Real.sqrt (m:ℝ)) (Real.sqrt_nonneg _))
    apply (hMax x).trans
    apply (le_div_iff₀ hs).mpr
    rw [mul_comm,← he]
    exact hUp
  · apply (div_le_iff₀ hs).mpr
    have he : (∫ t, F t) =
        (Real.sqrt (m:ℝ))^(n+1) • (∫ t, (ψ t)^m) := by
      simpa only [F,a,priceFourierScale,finrank_euclideanSpace_fin] using
        (Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Vec (n+1)))
          (fun t => (ψ t)^m) (R := Real.sqrt (m:ℝ)) (Real.sqrt_nonneg _))
    rw [he,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hLower
    rw [show f 0 = (∫ t, (ψ t)^m).re from hZero,mul_comm]
    exact hLower

end Diffuse
