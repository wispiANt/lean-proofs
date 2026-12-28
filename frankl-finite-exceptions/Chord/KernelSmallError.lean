module

public import Chord.NormalizedKernelCoefficients
public import Chord.RationalError

@[expose] public section

/-! Certified errors of the order-four normalized primitives used
in rectangles that meet the kernel origin. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

noncomputable def kernelEtaCore (m a : ℝ) : ℝ :=
  (normalizedMoment 0 m a-(psi 1 a)^2/2)/a

noncomputable def kernelEtaCoreTaylor (n : ℕ) (m a : ℝ) : ℝ :=
  (normalizedMomentTaylor 0 n m a-(normalizedPsiTaylor n a)^2/2)/a

theorem normalized_moment_zero_mem_Icc {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) :
    normalizedMoment 0 m a ∈ Icc (0 : ℝ) (1/2) := by
  have hψ : Continuous (fun x : ℝ => psi 1 x) := by
    unfold psi
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  let F (u : ℝ) := u*Real.exp (-m*a*(1-u))*psi 1 (a*u)
  have hF : Continuous F := by
    unfold F
    exact (by fun_prop : Continuous (fun u : ℝ => u*Real.exp (-m*a*(1-u)))).mul
      (hψ.comp (continuous_const.mul continuous_id))
  have hOn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : F u ∈ Icc (0 : ℝ) u := by
    have hP := psi_one_nonneg_le_one (mul_nonneg ha hu.1)
    have hE : Real.exp (-m*a*(1-u)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) ha)
        (sub_nonneg.mpr hu.2))
    exact ⟨mul_nonneg (mul_nonneg hu.1 (Real.exp_pos _).le) hP.1,
      (mul_le_of_le_one_right (mul_nonneg hu.1 (Real.exp_pos _).le) hP.2).trans
        (mul_le_of_le_one_right hu.1 hE)⟩
  have he : normalizedMoment 0 m a = ∫ u in (0 : ℝ)..1, F u := by simp [normalizedMoment,F]
  rw [he]
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) (fun u hu => (hOn u hu).1),?_⟩
  apply (intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    (hF.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _) (fun u hu => (hOn u hu).2)).trans_eq
  rw [show (fun u : ℝ => id u) = (fun u : ℝ => u^1) by funext u; simp]
  rw [integral_pow]
  norm_num

theorem normalized_kernel_small_errors {a m : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1/16))
    (hm : m ∈ Icc (0 : ℝ) 1) :
    RationalError a (psi 1 a) (normalizedPsiTaylor 4 a) 2 (1/40000000) ∧
    RationalError a (normalizedMoment 0 m a) (normalizedMomentTaylor 0 4 m a) 1 (1/12000000) ∧
    RationalError (1 : ℝ) (kernelEtaCore m a) (kernelEtaCoreTaylor 4 m a) 2 (1/2000000) ∧
    RationalError a (Real.exp (-(m*a))) (expTaylor 4 (-(m*a))) 2 (1/5000000) := by
  let P := psi 1 a
  let P' := normalizedPsiTaylor 4 a
  let K := normalizedMoment 0 m a
  let K' := normalizedMomentTaylor 0 4 m a
  let q := Real.exp (-(m*a))
  let q' := expTaylor 4 (-(m*a))
  have ha₀ : 0 < a := ha.1
  have ha₁ : a ≤ 1 := ha.2.trans (by norm_num)
  have hap : a^4 ≤ (1/16 : ℝ)^4 := pow_le_pow_left₀ ha₀.le ha.2 _
  have hap' : a^5 ≤ (1/16 : ℝ)^5 := pow_le_pow_left₀ ha₀.le ha.2 _
  have hP : P ∈ Icc 0 1 := psi_one_nonneg_le_one ha₀.le
  have hK : K ∈ Icc 0 (1/2) := normalized_moment_zero_mem_Icc ha₀.le hm.1
  have hQ : q ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm.1 ha₀.le))⟩
  have heP : |P-P'| ≤ a*(1/40000000) := by
    have hh := normalized_Y_error 4 ha₀.le
    suffices h : a^5/720 ≤ a*(1/40000000) by
      exact (by simpa only [show (4+2 : ℕ).factorial=720 by decide,Nat.cast_ofNat, P, P', normalizedPsiTaylor] using hh :
        |P-P'| ≤ a^5/720).trans h
    have hh' := mul_le_mul_of_nonneg_left hap ha₀.le
    norm_num at hh'
    nlinarith only [hh',ha₀]
  have heK : |K-K'| ≤ a*(1/12000000) := by
    have hh := normalizedMomentTaylor_error 0 4 hm ha₀.le
    have hR : a^5/120 ≤ 1/100000000 := by nlinarith only [hap']
    have hT := mul_le_mul_of_nonneg_left hap ha₀.le
    have hU := mul_le_mul_of_nonneg_left (show 1+a^5/120 ≤ 1+1/100000000 by linarith only [hR])
      (show 0 ≤ a^5/720 by positivity)
    apply (show |K-K'| ≤ (a^5/120+(1+a^5/120)*(a^5/720))/2 from by
      simpa only [show (4+1 : ℕ).factorial=120 by decide,show (4+2 : ℕ).factorial=720 by decide,
        Nat.cast_ofNat,zero_add] using hh).trans
    norm_num at hT
    nlinarith only [hT,hU,ha₀]
  have heQ : |q-q'| ≤ a*(1/5000000) := by
    have hmA : m*a ≤ a := mul_le_of_le_one_left ha₀.le hm.2
    have hh := exp_neg_taylor_error 4 (mul_nonneg hm.1 ha₀.le)
    calc
      _ ≤ a^5/120 := (show |q-q'| ≤ (m*a)^5/120 from by
        simpa only [show (4+1 : ℕ).factorial=120 by decide,Nat.cast_ofNat] using hh).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hm.1 ha₀.le) hmA _) (by norm_num))
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hap ha₀.le
        norm_num at hh
        nlinarith only [hh,ha₀]
  have haP : |P'| ≤ 2 := by
    have h := (abs_sub _ _).trans (add_le_add (show |P| ≤ 1 by rw [abs_of_nonneg hP.1]; exact hP.2) heP)
    rw [sub_sub_cancel] at h
    linarith only [h,ha₁]
  have haK : |K'| ≤ 1 := by
    have h := (abs_sub _ _).trans (add_le_add (show |K| ≤ 1/2 by rw [abs_of_nonneg hK.1]; exact hK.2) heK)
    rw [sub_sub_cancel] at h
    linarith only [h,ha₁]
  have haQ : |q'| ≤ 2 := by
    have h := (abs_sub _ _).trans (add_le_add (show |q| ≤ 1 by rw [abs_of_nonneg hQ.1]; exact hQ.2) heQ)
    rw [sub_sub_cancel] at h
    linarith only [h,ha₁]
  have hPE : |P^2-P'^2| ≤ 3*(a*(1/40000000)) := by
    rw [show P^2-P'^2 = (P+P')*(P-P') by ring,abs_mul]
    have h := (abs_add_le P P').trans (add_le_add (show |P| ≤ 1 by rw [abs_of_nonneg hP.1]; exact hP.2) haP)
    exact mul_le_mul (by linarith only [h]) heP (abs_nonneg _) (by norm_num)
  have heE : |kernelEtaCore m a-kernelEtaCoreTaylor 4 m a| ≤ 1/2000000 := by
    change |(K-P^2/2)/a-(K'-P'^2/2)/a| ≤ _
    rw [← sub_div,abs_div,abs_of_pos ha₀]
    apply (div_le_iff₀ ha₀).mpr
    rw [show K-P^2/2-(K'-P'^2/2)=(K-K')-(P^2-P'^2)/2 by ring]
    have h₂ : |(P^2-P'^2)/2| ≤ (3*(a*(1/40000000)))/2 := by
      rw [abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right hPE (by norm_num)
    have hh := (abs_sub (K-K') ((P^2-P'^2)/2)).trans (add_le_add heK h₂)
    linarith only [hh,ha₀]
  have hP₀ : |P-1| ≤ a/2 := by
    simpa [P,Finset.sum_range_one] using normalized_Y_error 0 ha₀.le
  have hK₀ : |K-1/2| ≤ a := by
    have hh := normalizedMomentTaylor_error 0 0 hm ha₀.le
    have hzero : normalizedMomentTaylor 0 0 m a = 1/2 := by simp [normalizedMomentTaylor]
    rw [hzero] at hh
    have hh' : |K-1/2| ≤ (a+(1+a)*(a/2))/2 := by norm_num at hh ⊢; exact hh
    exact hh'.trans (by nlinarith only [mul_nonneg ha₀.le (sub_nonneg.mpr ha₁)])
  have hPE₀ : |P^2-1| ≤ a := by
    rw [show P^2-1=(P+1)*(P-1) by ring,abs_mul]
    have h := (abs_add_le P 1).trans (add_le_add (show |P| ≤ 1 by rw [abs_of_nonneg hP.1]; exact hP.2)
      (show |(1 : ℝ)| ≤ 1 by norm_num))
    have hz := mul_le_mul h hP₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1+1)
    linarith only [hz]
  have hE₀ : |kernelEtaCore m a| ≤ 3/2 := by
    change |(K-P^2/2)/a| ≤ _
    rw [abs_div,abs_of_pos ha₀]
    apply (div_le_iff₀ ha₀).mpr
    rw [show K-P^2/2=(K-1/2)-(P^2-1)/2 by ring]
    have hh := abs_sub (K-1/2) ((P^2-1)/2)
    rw [abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    linarith only [hh,hK₀,hPE₀]
  have haE : |kernelEtaCoreTaylor 4 m a| ≤ 2 := by
    have hh := (abs_sub (kernelEtaCore m a) (kernelEtaCore m a-kernelEtaCoreTaylor 4 m a)).trans
      (add_le_add hE₀ heE)
    rw [sub_sub_cancel] at hh
    linarith only [hh]
  exact ⟨⟨by simpa using haP,by decide +kernel,by simpa using heP⟩,
    ⟨by simpa using haK,by decide +kernel,by simpa using heK⟩,
    ⟨by simpa using haE,by decide +kernel,by simpa using heE⟩,
    ⟨by simpa using haQ,by decide +kernel,by simpa using heQ⟩⟩

end Chord.AnalyticKernel
