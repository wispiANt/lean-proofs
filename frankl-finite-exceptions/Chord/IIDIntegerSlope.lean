module

public import Chord.IIDIntegerDeficitOne
public import Chord.Perturbation

@[expose] public section

/-! At an integer quota, any non-Bernoulli maximizer matching or beating
the binomial has a strictly larger slope. Moving the mean downward
then strictly increases its advantage. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord

theorem iid_integer_slope_gt {n k : ℕ} (hk : k ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m L : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : (k : ℝ) < ((n+1 : ℕ) : ℝ)*m)
    (hp₀ : 0 < iidLowerTail (n+1) μ k) (hp₁ : iidLowerTail (n+1) μ k < 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ ((k : ℝ)-y) = iidLowerTail (n+1) μ k-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hmatch : binCDF (n+1) k m ≤ iidLowerTail (n+1) μ k) :
    binomialSlope n k m < L := by
  let d := n+1
  let δ := (d : ℝ)*m-k
  let v := ∫ y, (y-m)^2 ∂μ
  let w := m*(1-m)
  let p := iidLowerTail d μ k
  let P := binCDF d k m
  let B := binomialSlope n k m
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have hd' : d ≠ 0 := by dsimp [d]; omega
  have hw := (variance_deficit μ id measurable_id hμ hm).1
  obtain ⟨hL,hv⟩ := quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact
  have hB : 0 < B :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hm₀ _))
      (pow_pos (sub_pos.mpr hm₁) _)
  have hδ : 0 < δ := sub_pos.mpr hb
  have hrate : 1-m+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*(1-m) := by
    have h := mul_pos hd (sub_pos.mpr hm₁)
    push_cast
    nlinarith only [h,hδ]
  have hmv := halfJ_mono_kernel_variance hd' (sub_nonneg.mpr hm₁.le) le_rfl
    (show 1-δ ≤ 1 by linarith only [hδ]) hv hw hrate hrate
  have hExact : P/B = (d : ℝ)*halfJ d (1-m) (1-δ) w := (binCDF_eq_halfJ hk hm₀ hm₁).1
  have hStrict := (iid_tilt_J_strict μ hμ hm hm₀ hm₁ hb hp₀ hp₁ hcontact hnBern).1
  have hStrict' : p/L < (d : ℝ)*halfJ d (1-m) (1-δ) v := by
    rw [halfJ,← integral_const_mul]
    simpa only [halfKernel_eq_g_pos,show 1-m+(1-δ)-1 = 1-m-δ by ring,
      mul_div_assoc,mul_assoc] using hStrict
  have hs : p/L < P/B := hStrict'.trans_le
    ((mul_le_mul_of_nonneg_left hmv hd.le).trans_eq hExact.symm)
  by_contra! h
  have hp : 0 < p := hp₀
  have h₁ : p/B ≤ p/L := div_le_div_of_nonneg_left hp.le hL h
  exact (h₁.trans_lt hs).not_ge (div_le_div_of_nonneg_right hmatch hB.le)

theorem iid_integer_local_excess {n k : ℕ} (hk : k ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m l : ℝ} (hm : (∫ y, y ∂μ) = m) (hl : l < m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : (k : ℝ) < ((n+1 : ℕ) : ℝ)*m)
    (hp₀ : 0 < iidLowerTail (n+1) μ k) (hp₁ : iidLowerTail (n+1) μ k < 1)
    (hmax : IsMaximizingIID (n+1) k m μ)
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (hmatch : binCDF (n+1) k m ≤ iidLowerTail (n+1) μ k) :
    ∃ m' ∈ Ioo l m, ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      (∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂ν) = m' ∧
      iidLowerTail (n+1) μ k-binCDF (n+1) k m <
        iidLowerTail (n+1) ν k-binCDF (n+1) k m' := by
  let d := n+1
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  obtain ⟨L,_,hcontact⟩ := maximizingIID_supporting_line μ hμ hm hm₀ hm₁ hmax
  have hL := iid_integer_slope_gt hk μ hμ hm hm₀ hm₁ hb hp₀ hp₁ hcontact hnBern hmatch
  obtain ⟨_,hv⟩ := quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact
  have hnon : ¬ ∀ᵐ y ∂μ, y = m := by
    intro hh
    have h' := integral_congr_ae (hh.mono fun y hy => congrArg (fun x : ℝ => (x-m)^2) hy)
    rw [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),integral_zero] at h'
    exact hv.ne' h'
  obtain ⟨aLow,haLow,aHigh,haHigh,F,G,hF,hG,hDF,hDG,hpert⟩ :=
    iid_two_sided_mean_perturbation μ hμ hm hnon hcontact
  let r (t : ℝ) := m+t/(d : ℝ)
  let E (t : ℝ) := F t-binCDF d k (r t)
  have hderiv : HasDerivAt (fun t : ℝ => binCDF d k (r t)) (-binomialSlope n k m) 0 := by
    have hi := ((hasDerivAt_id (0 : ℝ)).div_const (d : ℝ)).const_add m
    have hB : HasDerivAt (binCDF d k) (-(d : ℝ)*binomialSlope n k m) (r 0) := by
      rw [show r 0 = m by simp [r]]
      exact binCDF_hasDerivAt hk m
    have h := hB.comp 0 hi
    have he : -(d : ℝ)*binomialSlope n k m*(1/(d : ℝ)) = -binomialSlope n k m := by
      field_simp [hd.ne']
    rw [he] at h
    exact h
  have hE : HasDerivAt E (-L+binomialSlope n k m) 0 := by
    convert hDF.sub hderiv using 1
    ring
  have htrend := hE.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))
  have hneg : -L+binomialSlope n k m < 0 := by linarith only [hL]
  have hneg' := htrend.eventually (Iio_mem_nhds hneg)
  have hr : Continuous r := by dsimp [r]; fun_prop
  have hr0 : r 0 = m := by simp [r]
  have hl' : ∀ᶠ t in 𝓝[<] (0 : ℝ), l < r t := by
    have h := hr.continuousAt.tendsto.eventually (Ioi_mem_nhds (show l < r 0 by rwa [hr0]))
    exact h.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hts,htr⟩ := ((show ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Ioo aLow 0 from
    Ioo_mem_nhdsLT haLow).and (hneg'.and hl')).exists
  have hts' : (E t-E 0)/t < 0 := by simpa only [slope_def_field,sub_zero] using hts
  have hEt : E 0 < E t := by
    rcases div_neg_iff.mp hts' with h | h
    · exact sub_pos.mp h.1
    · exact False.elim (ht.2.not_ge h.2.le)
  obtain ⟨ν,hν,hνS,hνm,hνP⟩ := hpert t ⟨ht.1.le,ht.2.le.trans haHigh.le⟩
  rw [ite_eq_left ht.2.le] at hνP
  have hrt : r t < m := add_lt_of_neg_right _ (div_neg_of_neg_of_pos ht.2 hd)
  refine ⟨r t,⟨htr,hrt⟩,ν,hν,hνS,hνm,?_⟩
  simpa only [E,hF,hr0,hνP] using hEt

end Chord
