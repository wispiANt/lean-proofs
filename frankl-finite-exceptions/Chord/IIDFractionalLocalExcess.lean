module

public import Chord.FractionalQuotaSlope

@[expose] public section

/-! A strict supporting-slope advantage produces a nearby smaller
mean at which the excess over the shifted binomial is larger. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord

theorem iid_shifted_binomial_local_excess_left {n k : ℕ} (hk : k ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m l f b L : ℝ} (hm : (∫ y, y ∂μ) = m) (hl : l < m)
    (hb : b < ((n+1 : ℕ) : ℝ)*m) (hp₀ : 0 < iidLowerTail (n+1) μ b)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hL : binomialSlope n k (m-f/(n+1 : ℕ)) < L) :
    ∃ m' ∈ Ioo l m, ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      (∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂ν) = m' ∧
      iidLowerTail (n+1) μ b-binCDF (n+1) k (m-f/(n+1 : ℕ)) <
        iidLowerTail (n+1) ν b-binCDF (n+1) k (m'-f/(n+1 : ℕ)) := by
  let d := n+1
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  obtain ⟨_,hv⟩ := quota_slope_and_variance_pos μ hμ hm hb hp₀ hcontact
  have hnon : ¬ ∀ᵐ y ∂μ, y = m := by
    intro hh
    have h' := integral_congr_ae (hh.mono fun y hy => congrArg (fun x : ℝ => (x-m)^2) hy)
    rw [sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),integral_zero] at h'
    exact hv.ne' h'
  obtain ⟨aLow,haLow,aHigh,haHigh,F,G,hF,hG,hDF,hDG,hpert⟩ :=
    iid_two_sided_mean_perturbation μ hμ hm hnon hcontact
  let r (t : ℝ) := m+t/(d : ℝ)
  let z (t : ℝ) := r t-f/(d : ℝ)
  let E (t : ℝ) := F t-binCDF d k (z t)
  have hz : z 0 = m-f/(d : ℝ) := by simp [z,r]
  have hD : HasDerivAt z (1/(d : ℝ)) 0 := by
    exact ((((hasDerivAt_id (0 : ℝ)).div_const (d : ℝ)).const_add m).sub_const _)
  have hB : HasDerivAt (binCDF d k) (-(d : ℝ)*binomialSlope n k (m-f/(d : ℝ))) (z 0) := by
    rw [hz]
    exact binCDF_hasDerivAt hk _
  have hDER := hB.comp 0 hD
  have he : -(d : ℝ)*binomialSlope n k (m-f/(d : ℝ))*(1/(d : ℝ)) =
      -binomialSlope n k (m-f/(d : ℝ)) := by field_simp [hd.ne']
  rw [he] at hDER
  have hE : HasDerivAt E (-L-(-binomialSlope n k (m-f/(d : ℝ)))) 0 := hDF.sub hDER
  have htrend := hE.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (0 : ℝ))
  have hneg : -L-(-binomialSlope n k (m-f/(d : ℝ))) < 0 := by linarith only [hL]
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
  refine ⟨r t,⟨htr,add_lt_of_neg_right _ (div_neg_of_neg_of_pos ht.2 hd)⟩,ν,hν,hνS,hνm,?_⟩
  simpa only [E,hF,hz,hνP,z] using hEt

end Chord
