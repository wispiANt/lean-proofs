module

public import Chord.IndependentMeanTail
public import Chord.TiltStarHalf
public import Chord.BernoulliQuota
public import Chord.MeanMixture
public import Chord.ExtremalCompactness
public import Chord.VarianceDeficit

@[expose] public section

/-! At an integer quota exactly one below the mean, the variance ratio
comparison gives the binomial upper bound and strictness away from
Bernoulli laws. -/

open MeasureTheory Set ProbabilityTheory unitInterval

namespace Chord

private theorem iidIntegerDeficitOne_maximizer_strict {n k : ℕ} (hk : k ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
    {m : ℝ} (hm : (∫ x, x ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hmean : ((n+1 : ℕ) : ℝ)*m-k = 1)
    (hmax : IsMaximizingIID (n+1) k m μ)
    (hnBern : ¬ ∀ᵐ x ∂μ, x ∈ ({0,1} : Set ℝ)) :
    iidLowerTail (n+1) μ k < binCDF (n+1) k m := by
  let d := n+1
  let p := iidLowerTail d μ k
  let C := binCDF d k m
  let v := ∫ x, (x-m)^2 ∂μ
  let w := m*(1-m)
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hb : (k : ℝ) < (d : ℝ)*m := by linarith only [hmean]
  have hC₀ : 0 < C := by
    unfold C binCDF
    exact Finset.sum_pos' (fun j _ => by positivity)
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos k),by simpa using pow_pos (sub_pos.mpr hm₁) d⟩
  have hC₁ : C < 1 := by
    have h := binCDF_strictAntiOn (show k < d by dsimp [d]; omega)
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) ⟨hm₀.le,hm₁.le⟩ hm₀
    simpa only [binCDF_at_zero] using h
  by_cases hp₀ : 0 < p
  swap
  · exact (le_of_not_gt hp₀).trans_lt hC₀
  let U : UnitLaw m := ⟨μ,inferInstance,hμ,hm⟩
  have hp₁ : p < 1 := by
    have h := independentLowerTail_lt_one_of_mean_gt (fun _ : Fin d => U) (b := k) (by simpa using hb)
    simpa only [p,independentLowerTail,iidLowerTail_eq] using h
  obtain ⟨L,_,hcontact⟩ := maximizingIID_supporting_line μ hμ hm hm₀ hm₁ hmax
  obtain ⟨hL,hv⟩ := quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact
  have hvw : v ≤ w := (variance_deficit μ id measurable_id hμ hm).1
  have ha (a : ℝ) (ha' : 0 < a) : a+1-1 < ((d+1 : ℕ) : ℝ)*a := by
    have h := mul_pos hd ha'
    push_cast
    nlinarith only [h]
  have hmV := J_ratio_mono_of_density_ratio_antitone (d := d) (m := m) (δ := 1) hm₀ hm₁
    (by rw [sub_self,add_zero]; have h := ha (1-m) (sub_pos.mpr hm₁); linarith only [h])
    (ha m hm₀) (kernelDensity_ratio_antitone_of_large_deficit hm₀ hm₁ (by linarith only [hm₀]))
  have hmono := hmV hv (hv.trans_le hvw) hvw
  rw [sub_self] at hmono
  obtain ⟨hBpos,hBneg⟩ := binCDF_eq_halfJ hk hm₀ hm₁
  change C/binomialSlope n k m = (d : ℝ)*halfJ d (1-m) (1-((d : ℝ)*m-k)) w at hBpos
  change (1-C)/binomialSlope n k m = (d : ℝ)*halfJ d m ((d : ℝ)*m-k) w at hBneg
  rw [hmean,sub_self] at hBpos
  rw [hmean] at hBneg
  have hB : halfJ d (1-m) 0 w/halfJ d m 1 w = C/(1-C) := by
    have h := congrArg₂ (· / ·) hBpos hBneg
    rw [div_div_div_cancel_right₀, mul_div_mul_left _ _ hd.ne'] at h
    · exact h.symm
    · exact (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hm₀ _))
        (pow_pos (sub_pos.mpr hm₁) _)).ne'
  change halfJ d (1-m) 0 v/halfJ d m 1 v ≤ halfJ d (1-m) 0 w/halfJ d m 1 w at hmono
  rw [hB] at hmono
  have hNpos : 0 < halfJ d m 1 v := halfJ_pos hm₀.le hv (ha m hm₀)
  have hcomp := (div_le_iff₀ hNpos).mp hmono
  have hcomp' := mul_le_mul_of_nonneg_left hcomp hd.le
  rw [← mul_left_comm] at hcomp'
  obtain ⟨hpos,hneg⟩ := iid_tilt_J_strict μ hμ hm hm₀ hm₁ hb hp₀ hp₁ hcontact hnBern
  change p/L < (∫ t in Ioi 0, (d : ℝ)*v*Real.exp ((1-m-((d : ℝ)*m-k))*t)/
    (1+v*AnalyticKernel.g m t)^(d+1)) at hpos
  have hδ : (d : ℝ)*m-k ≤ 1 := hmean.le
  have hneg' := hneg hδ
  change (∫ t in Ioi 0, (d : ℝ)*v*Real.exp ((m+((d : ℝ)*m-k)-1)*t)/
    (1+v*AnalyticKernel.g m (-t))^(d+1)) < (1-p)/L at hneg'
  rw [hmean] at hpos hneg'
  have hp' : p/L < (d : ℝ)*halfJ d (1-m) 0 v := by
    rw [halfJ,← integral_const_mul]
    simpa only [add_zero,halfKernel_eq_g_pos,mul_assoc,mul_div_assoc] using hpos
  have hn' : (d : ℝ)*halfJ d m 1 v < (1-p)/L := by
    rw [halfJ,← integral_const_mul]
    simpa only [halfKernel_eq_g_neg,mul_assoc,mul_div_assoc] using hneg'
  have h := hp'.trans_le (hcomp'.trans (mul_le_mul_of_nonneg_left hn'.le
    (div_nonneg hC₀.le (sub_nonneg.mpr hC₁.le))))
  have hh : p < C/(1-C)*(1-p) := by
    rw [← mul_div_assoc] at h
    exact (div_lt_div_iff_of_pos_right hL).mp h
  rw [div_mul_eq_mul_div] at hh
  have hc := (lt_div_iff₀ (sub_pos.mpr hC₁)).mp hh
  nlinarith only [hc]

theorem iidIntegerDeficitOne {n k : ℕ} (hk : k ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) {m : ℝ} (hm : (∫ x, x ∂μ) = m)
    (hm₀ : 0 < m) (hm₁ : m < 1) (hmean : ((n+1 : ℕ) : ℝ)*m-k = 1) :
    iidLowerTail (n+1) μ k ≤ binCDF (n+1) k m ∧
      (iidLowerTail (n+1) μ k = binCDF (n+1) k m → ∀ᵐ x ∂μ, x ∈ ({0,1} : Set ℝ)) := by
  have H (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1)
      (hνm : (∫ x, x ∂ν) = m) (hmax : IsMaximizingIID (n+1) k m ν) :
      iidLowerTail (n+1) ν k ≤ binCDF (n+1) k m := by
    by_cases hBern : ∀ᵐ x ∂ν, x ∈ ({0,1} : Set ℝ)
    · let η : I := ⟨m,hm₀.le,hm₁.le⟩
      have he := iidSumLaw_eq_binomial (n+1) ν η hBern hνm
      change (iidSumLaw (n+1) ν).real (Iic (k : ℝ)) ≤ _
      rw [he,lowerTail_binomial (by omega : k ≤ n+1) η le_rfl (lt_add_one _)]
    · exact (iidIntegerDeficitOne_maximizer_strict hk ν hν hνm hm₀ hm₁ hmean hmax hBern).le
  obtain ⟨ν,hνp,hν,hνm,hmax⟩ := exists_maximizingIID (n+1) k m ⟨hm₀.le,hm₁.le⟩
  let := hνp
  have hbound := H ν hν hνm hmax
  refine ⟨(hmax μ hμ hm).trans hbound,fun he => ?_⟩
  have hmax' : IsMaximizingIID (n+1) k m μ := by
    intro ρ _ hρ hρm
    rw [he]
    exact (hmax ρ hρ hρm).trans hbound
  by_contra hBern
  exact (iidIntegerDeficitOne_maximizer_strict hk μ hμ hm hm₀ hm₁ hmean hmax' hBern).ne he

end Chord
