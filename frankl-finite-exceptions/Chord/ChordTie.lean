module

import all Mathlib.Basic.Real.Basic
public import Chord.ChordTieVariance

@[expose] public section

open MeasureTheory Set

namespace Chord

set_option maxHeartbeats 450000 in
theorem iid_star_chord_tie_strict {n k : ℕ} (hK : ChordKernelCondition)
    (hd : 7 ≤ n+1) (hk₀ : 0 < k) (hk : k < n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1)
    {m b f L : ℝ} (hm : (∫ y, y ∂μ) = m) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hb : b = k+f) (hf : f ∈ Ioo 0 1)
    (hδ : (n+1 : ℕ)*m-b ∈ Ioo (0 : ℝ) 1)
    (hq₁ : iidLowerTail (n+1) μ b < 1)
    (hcontact : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = iidLowerTail (n+1) μ b-L*(y-m))
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ))
    (htie : quotaChordLevel hk (Ioo_subset_Ico_self hf) ((n+1 : ℕ)*m) =
      quotaStar (n+1) k ((n+1 : ℕ)*m-b)) :
    iidLowerTail (n+1) μ b < quotaChordLevel hk (Ioo_subset_Ico_self hf) ((n+1 : ℕ)*m) := by
  let d := n+1
  let x := (d : ℝ)*m
  let δ := x-b
  let a := δ/(d : ℝ)
  let z := m-f/(d : ℝ)
  let p := quotaChordLevel hk (Ioo_subset_Ico_self hf) x
  let q := iidLowerTail d μ b
  let v := ∫ y, (y-m)^2 ∂μ
  let w := a*(1-a)
  let V := chordVarianceCap n k f m p
  have hd₀ : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hxm : x/(d : ℝ) = m := mul_div_cancel_left₀ _ hd₀.ne'
  have hx : x ∈ Ioo 0 (d : ℝ) :=
    ⟨mul_pos hd₀ hm₀,by simpa [x] using mul_lt_mul_of_pos_left hm₁ hd₀⟩
  obtain ⟨hp,hX⟩ := quotaChordLevel_spec hk (Ioo_subset_Ico_self hf) hx
  have hδ₀ : 0 < δ := hδ.1
  have hδ₁ : δ < 1 := hδ.2
  have hb₀ : 0 ≤ b := by rw [hb]; exact add_nonneg (Nat.cast_nonneg _) hf.1.le
  have hb' : b < x := sub_pos.mp hδ₀
  have hxa : (k : ℝ)+f+δ = x := by dsimp [δ]; rw [← hb]; ring
  have ha₀ : 0 < a := div_pos hδ₀ hd₀
  have haeq : a = m-b/(d : ℝ) := by dsimp [a,δ]; rw [sub_div,hxm]
  have ham : a ≤ m := haeq ▸ sub_le_self _ (div_nonneg hb₀ hd₀.le)
  have ha₁ := ham.trans_lt hm₁
  have hw : 0 < w := mul_pos ha₀ (sub_pos.mpr ha₁)
  have hstar : binCDF d 0 a ≤ p := by
    change p = quotaStar d k δ at htie
    rw [htie]
    simpa only [Nat.cast_zero,zero_add] using le_quotaStar (d := d) (Nat.zero_le k) δ
  have hzδ : ((k : ℝ)+δ)/(d : ℝ) = z := by
    dsimp only [δ,z]
    rw [hb,show (k : ℝ)+(x-((k : ℝ)+f)) = x-f by ring,sub_div,hxm]
  have hpRank : binCDF d k z ≤ p := by
    change p = quotaStar d k δ at htie
    rw [htie,← hzδ]
    exact le_quotaStar (d := d) (k := k) le_rfl δ
  have hδ' : 2/3 < δ := by
    by_contra! h
    have hx' : (k : ℝ)+f+δ ∈ Ioo 0 (d : ℝ) := hxa.symm ▸ hx
    have hh := quotaChordLevel_lt_star_of_small_deficit hk hk₀ (Ioo_subset_Ico_self hf) hδ₀ h hx'
    rw [hxa] at hh
    exact hh.ne htie
  have hSpace : 1 ≤ binQuantile (show k+1 < d by dsimp [d]; omega) p -
      binQuantile (show k < d by dsimp [d]; omega) p := by
    have hx' : (k : ℝ)+f+δ ∈ Ioo 0 (d : ℝ) := hxa.symm ▸ hx
    have h := quotaChordLevel_slope_ge_one_of_rank_ge hk hf ⟨hδ₀,hδ₁.le⟩ hx'
      (by rw [hzδ,hxa]; exact hpRank)
    simpa only [hxa] using h
  change q < p
  by_contra! hmatch
  have hq₀ : 0 < q := hp.1.trans_le hmatch
  have hwv : w < v := by
    by_contra! h
    have hstrict := iid_star_of_variance_le μ hμ hm hm₀ hm₁ hb₀ hb' hq₀ hq₁ hδ₁.le hcontact hnBern
      (by simpa only [w,haeq] using h)
    exact hstrict.not_ge (by simpa only [haeq] using hstar.trans hmatch)
  have hvV : v ≤ V := iid_variance_le_chordVarianceCap hk.le μ hμ hm hm₀ hm₁ hb hf.2.le hcontact hmatch
  have hlower : chordTiltRatio d m δ w ≤ p/(1-p) := by
    have h := chordTiltRatio_antitone_mean (Nat.cast_pos.mp hd₀) ha₀ ham hm₁ ⟨hδ₀,hδ₁.le⟩ hw
    have hA : (d : ℝ)*a-0 = δ := by dsimp only [a]; rw [mul_div_cancel₀ _ hd₀.ne',sub_zero]
    have h' := chordTiltRatio_eq_binomialOdds (n := n) (Nat.zero_le n) ha₀ ha₁
    change chordTiltRatio d a ((d : ℝ)*a-0) w = _ at h'
    rw [hA] at h'
    have hA₀ : 0 ≤ binCDF d 0 a := by unfold binCDF; positivity
    exact (h.trans_eq h').trans (chordOdds_mono hA₀ hstar hp.2)
  have hqOdds := iid_quota_odds_lt_tilt_ratio μ hμ hm hm₀ hm₁ hb' hq₀ hq₁ hcontact hnBern hδ₁.le
  have hthreshold : (2-m)/3 ≤ δ := by linarith only [hδ',hm₀]
  have hbound : chordTiltRatio d m δ v ≤ p/(1-p) := by
    by_cases hfBig : 2*m < f*(1+1/(d : ℝ))
    · have huV : chordTiltRatio d m δ V ≤ p/(1-p) := by
        let u := binQuantile (show k < d by dsimp [d]; omega) p
        let v' := binQuantile (show k+1 < d by dsimp [d]; omega) p
        have hKernel := hK hd hk₀ hk hf hp
        have hXX : (1-f)*u+f*v' = x := (closedBinomialChord_eq hk f hp).symm.trans hX
        have hargs : f*(1+1/(d : ℝ)) > 2*(((1-f)*u+f*v')/(d : ℝ)) := by rwa [hXX,hxm]
        have hvp : 0 < chordVarianceCap n k f (((1-f)*u+f*v')/(d : ℝ)) p := by
          rw [hXX,hxm]
          exact hw.trans (hwv.trans_le hvV)
        have hh := hKernel hargs hvp
        change ((2/3 < ((1-f)*u+f*v')-((k : ℝ)+f) ∧
          ((1-f)*u+f*v')-((k : ℝ)+f) < 1 ∧ 1 ≤ v'-u ∧
          binCDF d 0 ((((1-f)*u+f*v')-((k : ℝ)+f))/(d : ℝ)) ≤ p ∧
          ((((1-f)*u+f*v')-((k : ℝ)+f))/(d : ℝ))*(1-(((1-f)*u+f*v')-((k : ℝ)+f))/(d : ℝ)) <
          chordVarianceCap n k f (((1-f)*u+f*v')/(d : ℝ)) p) ∨
          ((1-f)*u+f*v')-((k : ℝ)+f) = 1) → _ at hh
        rw [hXX,hxm,← hb] at hh
        exact hh (Or.inl ⟨hδ',hδ₁,hSpace,hstar,hwv.trans_le hvV⟩)
      exact chordTiltRatio_le_of_variance_between (Nat.cast_pos.mp hd₀) hm₀ hm₁ ⟨hδ₀,hδ₁.le⟩
        hthreshold hw hwv.le hvV hlower huV
    · let W := z*(1-z)
      have hzδ' : (d : ℝ)*z-k = δ := by
        dsimp only [z]
        rw [mul_sub,mul_div_cancel₀ _ hd₀.ne',← show x=(d : ℝ)*m from rfl]
        dsimp [δ]
        rw [hb]
        ring
      have hz₀ : 0 < z := by apply pos_of_mul_pos_right _ hd₀.le
                                 ; linarith only [hzδ',hδ₀,Nat.cast_nonneg (α := ℝ) k]
      have hzm : z ≤ m := sub_le_self _ (div_nonneg hf.1.le hd₀.le)
      have hz₁ := hzm.trans_lt hm₁
      have hXX := (closedBinomialChord_eq hk f hp).symm.trans hX
      change (1-f)*binQuantile (show k < d by dsimp [d]; omega) p +
        f*binQuantile (show k+1 < d by dsimp [d]; omega) p = x at hXX
      have hd' := (chord_deficit_range_of_slope_ge_one hk (Ioo_subset_Ico_self hf) hp
        hSpace (by rw [hXX,← hb]; exact hδ') (by rw [hXX,← hb]; exact hδ₁.le)).2.2
      have hmode : (k : ℝ)*(d : ℝ) ≤ (n : ℝ)*(x-f) := by
        have hn : (3 : ℝ)*k+3 ≤ n := by exact_mod_cast (show 3*k+3 ≤ n by omega)
        have h := mul_le_mul_of_nonneg_left (show (2/3 : ℝ) ≤ δ from hδ'.le) (Nat.cast_nonneg (α := ℝ) n)
        have hx' : x-f = (k : ℝ)+δ := by rw [← hzδ']; dsimp [z,x]; rw [mul_sub,mul_div_cancel₀ _ hd₀.ne']; ring
        rw [hx']
        push_cast [d]
        nlinarith only [hn,h]
      have hvW : v ≤ W := hvV.trans (chordVarianceCap_le_adjacent_variance hk.le hm₀ hm₁ hb
        ⟨hf.1.le,hf.2.le⟩ hδ₀ hmode (le_of_not_gt hfBig) hpRank)
      have hR := chordTiltRatio_antitone_mean (Nat.cast_pos.mp hd₀) hz₀ hzm hm₁
        ⟨hδ₀,hδ₁.le⟩ (hw.trans hwv |>.trans_le hvW)
      have hO := chordTiltRatio_eq_binomialOdds hk.le hz₀ hz₁
      rw [hzδ'] at hO
      have hP₀ : 0 ≤ binCDF d k z := by unfold binCDF; positivity
      have hupper := (hR.trans_eq hO).trans (chordOdds_mono hP₀ hpRank hp.2)
      exact chordTiltRatio_le_of_variance_between (Nat.cast_pos.mp hd₀) hm₀ hm₁ ⟨hδ₀,hδ₁.le⟩
        hthreshold hw hwv.le hvW hlower hupper
  exact (hqOdds.trans_le hbound).not_ge (chordOdds_mono hp.1.le hmatch hq₁)

end Chord
