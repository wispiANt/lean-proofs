module

public import Chord.EnvelopeSwitch
public import Chord.FractionalEnvelopeEndpoints

@[expose] public section

/-! The strict finite star–chord envelope for a fractional quota and
deficit less than one, from the scalar kernel condition. -/

open Set MeasureTheory

namespace Chord

private theorem maximalQuotaTail_rank_lower_of_chord_gt_star {n k : ℕ}
    (hk₀ : 0 < k) (hk : k < n) {b f x : ℝ}
    (hb : b = k+f) (hf : f ∈ Ioo 0 1) (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ))
    (hδ : x-b ∈ Ioo (0 : ℝ) 1)
    (hS : quotaStar (n+1) k (x-b) < quotaChordLevel hk (Ioo_subset_Ico_self hf) x)
    (hP : quotaChordLevel hk (Ioo_subset_Ico_self hf) x ≤ maximalQuotaTail (n+1) b x) :
    maximalQuotaTail (n+1) b x ∈ Ioo 0 1 ∧
      (k : ℝ) ≤ binQuantile (show k < n+1 by omega) (maximalQuotaTail (n+1) b x) ∧
      ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        (∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1) ∧ (∫ y, y ∂μ) = x/(n+1 : ℕ) ∧
        iidLowerTail (n+1) μ b = maximalQuotaTail (n+1) b x ∧
        ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ) := by
  let d := n+1
  let m := x/(d : ℝ)
  let p := maximalQuotaTail d b x
  have hD := hx.1.trans hx.2
  have hxm : (d : ℝ)*m = x := mul_div_cancel₀ _ hD.ne'
  have hm₀ := div_pos hx.1 hD
  have hm₁ := (div_lt_one hD).mpr hx.2
  have hbx : b < x := sub_pos.mp hδ.1
  obtain ⟨hp,μ,hμp,hμ,hm,hp',hmax,hn⟩ :=
    maximalQuotaTail_attained_fractional_nonBern hk hb hf hx hbx hP
  let := hμp
  have hE : 2/3 < x-b := by
    by_contra! h
    have he : (k : ℝ)+f+(x-b) = x := by rw [← hb]; ring
    have hh := quotaChordLevel_lt_star_of_small_deficit hk hk₀ (Ioo_subset_Ico_self hf)
      hδ.1 h (he.symm ▸ hx)
    rw [he] at hh
    exact hh.not_ge hS.le
  have hstar : binCDF d 0 (m-b/(d : ℝ)) ≤ iidLowerTail d μ b := by
    rw [hp',show m-b/(d : ℝ)=(x-b)/(d : ℝ) by dsimp only [m]; rw [sub_div]]
    exact (by simpa only [Nat.cast_zero,zero_add] using le_quotaStar (d := d) (Nat.zero_le k) (x-b) :
      binCDF d 0 ((x-b)/(d : ℝ)) ≤ quotaStar d k (x-b)).trans (hS.le.trans hP)
  have hb₀ : 0 ≤ b := hb ▸ add_nonneg (Nat.cast_nonneg _) hf.1.le
  obtain ⟨L,_,hC⟩ := maximizingIID_supporting_line μ hμ hm hm₀ hm₁ hmax
  have hhalf : p < 1/2 := by
    rw [← show iidLowerTail d μ b = p from hp']
    apply iid_star_at_most_half μ hμ hm hm₀ hm₁ hb₀ (hxm.symm ▸ hbx)
      (hp'.symm ▸ hp.1) (hp'.symm ▸ hp.2)
    · rw [hxm]; exact hδ.2.le
    · rw [hxm]; linarith only [hE,hm₀]
    · exact hC
    · exact hn
    · exact hstar
  have hmedian := binCDF_at_integer_mean_gt_half hk₀ hk.le
  have hkd : k < d := by dsimp [d]; omega
  let u := binQuantile hkd p
  have hu := binQuantile_spec hkd hp
  have hkD : (k : ℝ) ∈ Icc 0 (d : ℝ) := ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hkd.le⟩
  have hku : (k : ℝ) ≤ u := by
    by_contra! h
    have hh := (binCDF_total_strictAntiOn hkd).antitoneOn (Ioo_subset_Icc_self hu.1) hkD h.le
    rw [hu.2] at hh
    exact (hhalf.trans hmedian).not_ge hh
  exact ⟨hp,hku,μ,hμp,hμ,hm,hp',hn⟩

set_option maxHeartbeats 470000 in
theorem maximalQuotaTail_lt_fractional_envelope {n k : ℕ} (hK : ChordKernelCondition)
    (hd : 7 ≤ n+1) (hk₀ : 0 < k) (hk : k < n) {b f x : ℝ}
    (hb : b = k+f) (hf : f ∈ Ioo 0 1) (hδ : x-b ∈ Ioo (0 : ℝ) 1) :
    maximalQuotaTail (n+1) b x <
      max (quotaChordLevel hk (Ioo_subset_Ico_self hf) x) (quotaStar (n+1) k (x-b)) := by
  let d := n+1
  let M := maximalQuotaTail d b
  let C := quotaChordLevel hk (Ioo_subset_Ico_self hf)
  let S (t : ℝ) := quotaStar d k (t-b)
  have hb₀ : 0 < b := hb ▸ add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hf.1
  have hbd : b+1 < (d : ℝ) := by
    have hh : ((k : ℕ) : ℝ)+2 ≤ (d : ℝ) := by exact_mod_cast (show k+2 ≤ d by dsimp [d]; omega)
    rw [hb]
    linarith only [hh,hf.2]
  have hbx : b < x := sub_pos.mp hδ.1
  have hxe : x < b+1 := by linarith only [hδ.2]
  have hx : x ∈ Ioo 0 (d : ℝ) := ⟨hb₀.trans hbx,hxe.trans hbd⟩
  have hdom (t : ℝ) (ht : t ∈ Icc b (b+1)) : t ∈ Ioo 0 (d : ℝ) :=
    ⟨hb₀.trans_le ht.1,ht.2.trans_lt hbd⟩
  have hC : ContinuousOn C (Icc b (b+1)) :=
    fun t ht => (continuousAt_quotaChordLevel hk (Ioo_subset_Ico_self hf) (hdom t ht)).continuousWithinAt
  have hS : Continuous S := (continuous_quotaStar d k).comp (continuous_id.sub continuous_const)
  have hCspec (t : ℝ) (ht : t ∈ Icc b (b+1)) :=
    quotaChordLevel_spec hk (Ioo_subset_Ico_self hf) (hdom t ht)
  have hTie (t : ℝ) (ht : t ∈ Ioo b (b+1)) (he : C t = S t) : M t < C t :=
    maximalQuotaTail_lt_at_fractional_tie hK hd hk₀ hk hb hf (hdom t (Ioo_subset_Icc_self ht))
      ⟨sub_pos.mpr ht.1,by linarith only [ht.2]⟩ he
  change M x < max (C x) (S x)
  by_contra! h
  rcases lt_trichotomy (S x) (C x) with hSC | hEq | hCS
  · have hSb : 1 ≤ S b := by
      have hh := le_quotaStar (d := d) (Nat.zero_le k) (b-b)
      simpa only [S,sub_self,Nat.cast_zero,zero_add,zero_div,binCDF_at_zero] using hh
    have hbCS : C b < S b := ((hCspec b ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩).1.2).trans_le hSb
    obtain ⟨r,hr,hrEq,hrAbove⟩ := last_envelope_tie hbx
      (hC.mono (Icc_subset_Icc_right hxe.le)) hS.continuousOn hbCS hSC
    have hMr := hTie r ⟨hr.1,hr.2.trans hxe⟩ hrEq
    have hrD : r ∈ Icc b (b+1) := ⟨hr.1.le,hr.2.le.trans hxe.le⟩
    have hEr : chordExcess hk b f r < 0 := by
      have hh := closedBinomialChord_strictAntiOn hk (Ioo_subset_Ico_self hf)
        (show M r ∈ Icc 0 1 from maximizingIIDValue_mem)
        (Ioo_subset_Icc_self (hCspec r hrD).1) hMr
      rw [(hCspec r hrD).2] at hh
      exact sub_neg.mpr hh
    have hEx : 0 ≤ chordExcess hk b f x := by
      have hh := antitone_closedBinomialChord hk ⟨hf.1.le,hf.2.le⟩ ((le_max_left _ _).trans h)
      rw [(hCspec x ⟨hbx.le,hxe.le⟩).2] at hh
      exact sub_nonneg.mpr hh
    have hh := chordExcess_persists_on_interval hk hb (Ioo_subset_Ico_self hf)
      hr.2 hr.1.le (hb₀.trans hr.1).le hx.2 hEx
    apply hEr.not_ge
    apply hEx.trans
    apply (hh ?_).le
    intro t ht he
    have htD : t ∈ Icc b (b+1) := ⟨hr.1.le.trans ht.1.le,ht.2.trans hxe.le⟩
    have hT : C t ≤ M t := by
      by_contra! hp
      have hh := closedBinomialChord_strictAntiOn hk (Ioo_subset_Ico_self hf)
        (show M t ∈ Icc 0 1 from maximizingIIDValue_mem)
        (Ioo_subset_Icc_self (hCspec t htD).1) hp
      rw [(hCspec t htD).2] at hh
      exact (sub_neg.mpr hh).not_ge (hEx.trans he)
    have htδ : t-b ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (hr.1.trans ht.1),by
      have hh := ht.2.trans_lt hxe
      linarith only [hh]⟩
    exact maximalQuotaTail_rank_lower_of_chord_gt_star hk₀ hk hb hf (hdom t htD) htδ (hrAbove t ht) hT
  · exact (hTie x ⟨hbx,hxe⟩ hEq.symm).not_ge ((le_max_left _ _).trans h)
  · obtain ⟨r,hr,hrCS,hrEnd,hrBelow⟩ := next_envelope_tie_or_end hxe
      (hC.mono (Icc_subset_Icc_left hbx.le)) hS.continuousOn hCS
    have hMr : M r < S r := by
      by_cases he : r = b+1
      · subst r
        have hS₁ : S (b+1) = quotaStar d k 1 := by dsimp [S]; rw [show b+1-b=1 by ring]
        rw [hS₁] at hrCS ⊢
        exact maximalQuotaTail_lt_star_at_fractional_endpoint hK hd hk₀ hk hb hf
          (hdom (b+1) ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩) hrCS
      · have heq : C r = S r := hrEnd.resolve_left he
        rw [← heq]
        exact hTie r ⟨hbx.trans hr.1,hr.2.lt_of_ne he⟩ heq
    have hEr : starExcess d k b r < 0 := sub_neg.mpr hMr
    have hEx : 0 ≤ starExcess d k b x := sub_nonneg.mpr ((le_max_right _ _).trans h)
    have hright := right_persistence_of_upperSemicontinuous hr.1
      ((upperSemicontinuous_starExcess d k b).upperSemicontinuousOn (Icc x r))
    apply hEr.not_ge
    apply hEx.trans
    apply (hright ?_).le
    intro t ht hEt
    have hbelow := hbx.trans_le ht.1
    have htD : t ∈ Icc b (b+1) := ⟨hbelow.le,ht.2.le.trans hr.2⟩
    have hstar : S t ≤ M t := sub_nonneg.mp (hEx.trans hEt)
    obtain ⟨hp,μ,hμp,hμ,hm,hp',_,hn⟩ :=
      maximalQuotaTail_attained_fractional_nonBern hk hb hf (hdom t htD) hbelow
        ((hrBelow t ht).le.trans hstar)
    exact starExcess_eventually_persists_right hk.le (hb ▸ le_add_of_nonneg_right hf.1.le)
      (hdom t htD) hbelow (by linarith only [htD.2]) hp (hEx.trans hEt) ⟨μ,hμp,hμ,hm,hp',hn⟩

end Chord
