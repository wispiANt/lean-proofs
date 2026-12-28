module

public import Chord.RatioOneCrossing
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! An order-connected negative set permits at most two crossings.
Handle all endpoint cases in the weighted ratio comparison. -/

open MeasureTheory Set Filter

namespace Chord

theorem weighted_endpoint_bound_of_connected_negative (m : ℕ) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (q : ℝ → ℝ) (hconnected : {t : ℝ | 0 < t ∧ q t < 0}.OrdConnected)
    (hIA : IntegrableOn (fun t => ratioWeight m a t*q t) (Ioi 0))
    (hIB : IntegrableOn (fun t => ratioWeight m b t*q t) (Ioi 0))
    (hIC : IntegrableOn (fun t => ratioWeight m c t*q t) (Ioi 0))
    (hB : (∫ t in Ioi 0, ratioWeight m b t*q t) = 0) :
    0 ≤ (∫ t in Ioi 0, ratioWeight m a t*q t) ∨
      0 ≤ (∫ t in Ioi 0, ratioWeight m c t*q t) := by
  let S := {t : ℝ | 0 < t ∧ q t < 0}
  have hsingleton (s : ℝ) : ∀ᵐ t ∂volume, t ≠ s :=
    measure_eq_zero_iff_ae_notMem.mp (show volume ({s} : Set ℝ) = 0 by simp)
  have hb : 0 ≤ b := ha.trans hab.le
  have hpos (d : ℝ) (hd : 0 ≤ d) {t : ℝ} (ht : 0 ≤ t) : 0 < ratioWeight m d t := by
    unfold ratioWeight
    positivity
  by_cases hS : S.Nonempty
  swap
  · left
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have hq : 0 ≤ q t := le_of_not_gt (fun h => hS ⟨t,ht,h⟩)
    exact mul_nonneg (hpos a ha ht.le).le hq
  let l := sInf S
  have hbelow : BddBelow S := ⟨0,fun _ h => (show (0 : ℝ) < _ from h.1).le⟩
  have hl : 0 ≤ l := le_csInf hS fun _ h => (show (0 : ℝ) < _ from h.1).le
  have hleft (t : ℝ) (ht : 0 < t) (htl : t < l) : 0 ≤ q t :=
    le_of_not_gt (fun hq => htl.not_ge (csInf_le hbelow (show t ∈ S from ⟨ht,hq⟩)))
  have hin (t : ℝ) (ht : l < t) (hu : ∃ u ∈ S, t < u) : q t < 0 := by
    obtain ⟨s,hs,hst⟩ := exists_lt_of_csInf_lt hS ht
    obtain ⟨u,hu,hut⟩ := hu
    exact (hconnected.out hs hu ⟨hst.le,hut.le⟩).2
  by_cases hbound : BddAbove S
  · let u := sSup S
    obtain ⟨t,ht⟩ := hS
    have hlu : l ≤ u := (csInf_le hbelow ht).trans (le_csSup hbound ht)
    have hright (t : ℝ) (ht : 0 < t) (hut : u < t) : 0 ≤ q t :=
      le_of_not_gt (fun hq => hut.not_ge (le_csSup hbound (show t ∈ S from ⟨ht,hq⟩)))
    have hmid (t : ℝ) (hlt : l < t) (htu : t < u) : q t < 0 :=
      hin t hlt (exists_lt_of_lt_csSup ⟨_,ht⟩ htu)
    by_cases he : l = u
    · left
      have hS₀ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ l :=
        ae_restrict_of_ae (hsingleton l)
      apply integral_nonneg_of_ae
      filter_upwards [hS₀,ae_restrict_mem measurableSet_Ioi] with t ht ht₀
      have hq : 0 ≤ q t := by
        rcases ht.lt_or_gt with h | h
        · exact hleft t ht₀ h
        · exact hright t ht₀ (he ▸ h)
      exact mul_nonneg (hpos a ha ht₀.le).le hq
    have hlu' := hlu.lt_of_ne he
    by_cases hl₀ : l = 0
    · left
      have hs (t : ℝ) (ht : 0 < t) : (t-u)*(-q t) ≤ 0 := by
        rcases lt_trichotomy t u with h | rfl | h
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le)
            (neg_nonneg.mpr (hmid t (hl₀.symm ▸ ht) h).le)
        · simp
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le)
            (neg_nonpos.mpr (hright t ht h))
      have hIA' : IntegrableOn (fun t => ratioWeight m a t*(-q t)) (Ioi 0) := by
        convert hIA.neg using 1
        funext t
        exact mul_neg _ _
      have hIB' : IntegrableOn (fun t => ratioWeight m b t*(-q t)) (Ioi 0) := by
        convert hIB.neg using 1
        funext t
        exact mul_neg _ _
      have h := weighted_integrals_one_crossing m ha hab (hl.trans hlu) volume (fun t => -q t) hs hIA' hIB'
      simp only [mul_neg,integral_neg,hB,neg_zero] at h
      exact nonneg_of_mul_nonneg_right (neg_nonpos.mp h) (div_pos (hpos b hb (hl.trans hlu))
        (hpos a ha (hl.trans hlu)))
    · let q' (t : ℝ) := if t = l ∨ t = u then 0 else q t
      have hq' : q' =ᵐ[volume.restrict (Ioi (0 : ℝ))] q := by
        have h₀ : ∀ᵐ t ∂volume, t ≠ l := hsingleton _
        have h₁ : ∀ᵐ t ∂volume, t ≠ u := hsingleton _
        exact ae_restrict_of_ae ((h₀.and h₁).mono (fun _ h => by simp [q',h.1,h.2]))
      have hi (d : ℝ) : (fun t => ratioWeight m d t*q' t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
          (fun t => ratioWeight m d t*q t) := hq'.mono fun _ h => congrArg (ratioWeight m d _ * ·) h
      have hA' := hIA.congr (hi a).symm
      have hB' := hIB.congr (hi b).symm
      have hC' := hIC.congr (hi c).symm
      have hB₀ : (∫ t in Ioi 0, ratioWeight m b t*q' t) = 0 :=
        (integral_congr_ae (hi b)).trans hB
      have hsign (t : ℝ) (ht : 0 < t) : 0 ≤ ((t-l)*(t-u))*q' t := by
        rcases lt_trichotomy t l with h | rfl | h
        · have hu' := h.trans hlu'
          rw [show q' t = q t by simp [q',h.ne,hu'.ne]]
          exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
            (sub_nonpos.mpr hu'.le)) (hleft t ht h)
        · simp
        · rcases lt_trichotomy t u with h' | rfl | h'
          · rw [show q' t = q t by simp [q',h.ne',h'.ne]]
            exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
              (sub_nonneg.mpr h.le) (sub_nonpos.mpr h'.le)) (hmid t h h').le
          · simp
          · rw [show q' t = q t by simp [q',h.ne',h'.ne']]
            exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr h'.le)) (hright t ht h')
      have h := weighted_integrals_two_crossings m ha hab hbc hl hlu' volume q'
        (by simp [q']) (by simp [q']) hsign hA' hB' hC' hB₀
      rwa [integral_congr_ae (hi a),integral_congr_ae (hi c)] at h
  · have hu (t : ℝ) : ∃ u ∈ S, t < u := by
      by_contra! h
      exact hbound ⟨t,h⟩
    have hs (t : ℝ) (ht : 0 < t) : (t-l)*q t ≤ 0 := by
      rcases lt_trichotomy t l with h | rfl | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (hleft t ht h)
      · simp
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (hin t h (hu t)).le
    right
    have h := weighted_integrals_one_crossing m hb hbc hl volume q hs hIB hIC
    simpa only [hB,mul_zero] using h

end Chord
