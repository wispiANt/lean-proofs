module

public import Chord.ChordKernelCondition

@[expose] public section

/-! The high fractional-part endpoint of the finite chord envelope
follows from the unit-deficit alternative of the scalar condition. -/

open MeasureTheory Set

namespace Chord

set_option maxHeartbeats 330000 in
theorem iid_chord_unit_deficit_of_kernel {n k : ℕ} (hK : ChordKernelCondition)
    (hd₇ : 7 ≤ n+1) (hk₀ : 0 < k) (hk : k < n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f L : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ∈ Ioo 0 1)
    (hδ : (n+1 : ℕ)*m-b = 1) (hflarge : 2*m < f*(1+1/(n+1 : ℕ)))
    (hp₁ : iidLowerTail (n+1) μ b < 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    iidLowerTail (n+1) μ b < quotaChordLevel hk (Ioo_subset_Ico_self hf) ((n+1 : ℕ)*m) := by
  let d := n+1
  let x := (d : ℝ)*m
  let p := quotaChordLevel hk (Ioo_subset_Ico_self hf) x
  let q := iidLowerTail d μ b
  let V := chordVarianceCap n k f m p
  let w := ∫ y, (y-m)^2 ∂μ
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hxm : x/(d : ℝ) = m := mul_div_cancel_left₀ _ hd.ne'
  have hx : x ∈ Ioo 0 (d : ℝ) := ⟨mul_pos hd hm₀,by
    have h := mul_lt_mul_of_pos_left hm₁ hd
    simpa [x] using h⟩
  obtain ⟨hp,hX⟩ := quotaChordLevel_spec hk (Ioo_subset_Ico_self hf) hx
  have hb' : b < x := by linarith only [hδ]
  change q < p
  by_contra! h
  have hq₀ : 0 < q := hp.1.trans_le h
  obtain ⟨_,hw⟩ := quota_slope_and_variance_pos μ hμ hm hb' hq₀ hcontact
  have hwV : w ≤ V := iid_variance_le_chordVarianceCap hk.le μ hμ hm hm₀ hm₁ hb hf.2.le hcontact h
  have hV := hw.trans_le hwV
  have hpq := iid_quota_odds_lt_tilt_ratio μ hμ hm hm₀ hm₁ hb' hq₀ hp₁ hcontact hnBern hδ.le
  change q/(1-q) < chordTiltRatio d m (x-b) w at hpq
  rw [hδ] at hpq
  have hPos : 1-m+(1-(1 : ℝ))-1 < ((d+1 : ℕ) : ℝ)*(1-m) := by
    have h := mul_pos hd (sub_pos.mpr hm₁)
    push_cast
    linarith only [h]
  have hNeg : m+1-1 < ((d+1 : ℕ) : ℝ)*m := by
    have h := mul_pos hd hm₀
    push_cast
    linarith only [h]
  have hMono := J_ratio_mono_of_density_ratio_antitone hm₀ hm₁ hPos hNeg
    (kernelDensity_ratio_antitone_of_large_deficit hm₀ hm₁ (by linarith only [hm₀]))
  have hSide : chordTiltRatio d m 1 w ≤ chordTiltRatio d m 1 V := hMono hw hV hwV
  have hKernel := hK hd₇ hk₀ hk hf hp
  rw [closedBinomialChord_eq hk f hp] at hX
  let u := binQuantile (show k < d by omega) p
  let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
  have hXX : (1-f)*u+f*v = x := hX
  change f*(1+1/(d : ℝ)) > 2*(((1-f)*u+f*v)/(d : ℝ)) →
    0 < chordVarianceCap n k f (((1-f)*u+f*v)/(d : ℝ)) p →
    ((2/3 < (1-f)*u+f*v-((k : ℝ)+f) ∧ (1-f)*u+f*v-((k : ℝ)+f) < 1 ∧ 1 ≤ v-u ∧
      binCDF d 0 (((1-f)*u+f*v-((k : ℝ)+f))/(d : ℝ)) ≤ p ∧
      (((1-f)*u+f*v-((k : ℝ)+f))/(d : ℝ))*(1-((1-f)*u+f*v-((k : ℝ)+f))/(d : ℝ)) <
        chordVarianceCap n k f (((1-f)*u+f*v)/(d : ℝ)) p) ∨ (1-f)*u+f*v-((k : ℝ)+f) = 1) →
    chordTiltRatio d (((1-f)*u+f*v)/(d : ℝ)) ((1-f)*u+f*v-((k : ℝ)+f))
      (chordVarianceCap n k f (((1-f)*u+f*v)/(d : ℝ)) p) ≤ p/(1-p) at hKernel
  rw [hXX,hxm,← hb,hδ] at hKernel
  have hK' := hKernel hflarge hV (Or.inr rfl)
  have hord : p/(1-p) ≤ q/(1-q) :=
    (div_le_div_of_nonneg_left hp.1.le (sub_pos.mpr hp₁) (sub_le_sub_left h 1)).trans
      (div_le_div_of_nonneg_right h (sub_nonneg.mpr hp₁.le))
  exact (hpq.trans_le (hSide.trans hK')).not_ge hord

end Chord
