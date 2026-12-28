module

public import Chord.ChordCurveAverage
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! A strictly decreasing density ratio gives a strictly negative
weighted first moment at a zero of the signed residual. -/

open Set MeasureTheory Filter

namespace Chord

open AnalyticKernel

theorem integral_mul_lt_zero_of_antitone_residual
    {f q τ : ℝ → ℝ}
    (hf : ∀ t ∈ Ioi (0 : ℝ), 0 < f t)
    (hq : StrictAntiOn q (Ioi 0)) (hqc : ContinuousOn q (Ioi 0))
    (hτ : StrictMonoOn τ (Ioi 0))
    (hI : IntegrableOn (fun t => f t*q t) (Ioi 0))
    (hJ : IntegrableOn (fun t => τ t*(f t*q t)) (Ioi 0))
    (hzero : ∫ t in Ioi 0, f t*q t = 0) :
    (∫ t in Ioi 0, τ t*(f t*q t)) < 0 := by
  have hμ : volume.restrict (Ioi (0 : ℝ)) ≠ 0 := by
    intro h
    have he := congrArg (fun μ : Measure ℝ => μ univ) h
    simp [Measure.restrict_apply] at he
  have hnz : ¬ ∀ᵐ t ∂volume.restrict (Ioi 0), f t*q t = 0 := by
    intro h
    have hzeros : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∈ Ioi 0 ∧ q t = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,h] with t ht he
      exact ⟨ht,(mul_eq_zero.mp he).resolve_left (hf t ht).ne'⟩
    have hEx : ∃ t ∈ Ioi (0 : ℝ), q t = 0 := by
      by_contra! hn
      have hempty := hzeros.mono (fun _ ht => hn _ ht.1 ht.2)
      exact hμ (by simpa only [eventually_false_iff_eq_bot,ae_eq_bot] using hempty)
    obtain ⟨z,hz,hqz⟩ := hEx
    have hzAE : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ z :=
      ae_restrict_of_ae (Measure.ae_ne volume z)
    have hempty := (hzeros.and hzAE).mono
      (fun _ ht => ht.2 (hq.injOn ht.1.1 hz (ht.1.2.trans hqz.symm)))
    exact hμ (by simpa only [eventually_false_iff_eq_bot,ae_eq_bot] using hempty)
  have hp : ∃ t ∈ Ioi (0 : ℝ), 0 < q t := by
    by_contra! hn
    have he : ∫ t in Ioi 0, -(f t*q t) = 0 := by rw [integral_neg,hzero,neg_zero]
    have hnon : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ -(f t*q t) :=
      (ae_restrict_mem measurableSet_Ioi).mono
        (fun t ht => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hf t ht).le (hn t ht)))
    exact hnz (((integral_eq_zero_iff_of_nonneg_ae hnon hI.neg).mp he).mono
      (fun _ h => neg_eq_zero.mp h))
  have hn : ∃ t ∈ Ioi (0 : ℝ), q t < 0 := by
    by_contra! hn
    have hnon : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ f t*q t :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => mul_nonneg (hf t ht).le (hn t ht))
    exact hnz ((integral_eq_zero_iff_of_nonneg_ae hnon hI).mp hzero)
  obtain ⟨l,hl,hlp⟩ := hp
  obtain ⟨r,hr,hrn⟩ := hn
  have hlr : l < r := lt_of_not_ge (fun h =>
    ((hrn.trans hlp).not_ge (hq.antitoneOn hr hl h)))
  have hdom : Icc l r ⊆ Ioi (0 : ℝ) := fun _ hx => (mem_Ioi.mp hl).trans_le hx.1
  obtain ⟨c,hc,hq₀⟩ := intermediate_value_Icc' hlr.le (hqc.mono hdom) ⟨hrn.le,hlp.le⟩
  let G (t : ℝ) := (τ c-τ t)*(f t*q t)
  have hG : IntegrableOn G (Ioi 0) := by
    refine ((hI.const_mul (τ c)).sub hJ).congr (ae_of_all _ ?_)
    intro t
    change τ c*(f t*q t)-τ t*(f t*q t) = (τ c-τ t)*(f t*q t)
    ring
  have hGpos : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < G t := by
    have hsing : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ c :=
      ae_restrict_of_ae (Measure.ae_ne volume c)
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hsing] with t ht ht'
    rcases lt_or_gt_of_ne ht' with h | h
    · exact mul_pos (sub_pos.mpr (hτ ht (hdom hc) h))
        (mul_pos (hf t ht) (hq₀ ▸ hq ht (hdom hc) h))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hτ (hdom hc) ht h))
        (mul_neg_of_pos_of_neg (hf t ht) (hq₀ ▸ hq (hdom hc) ht h))
  have hInt : 0 < ∫ t in Ioi (0 : ℝ), G t := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae (hGpos.mono (fun _ h => h.le)))
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hGpos.mono (fun _ h => h.le)) hG).mp he.symm
    have hempty := (hz.and hGpos).mono (fun _ hx => hx.2.ne' hx.1)
    exact hμ (by simpa only [eventually_false_iff_eq_bot,ae_eq_bot] using hempty)
  have he : (∫ t in Ioi 0, G t) =
      -(∫ t in Ioi 0, τ t*(f t*q t)) := by
    unfold G
    simp_rw [sub_mul]
    rw [integral_sub (hI.const_mul (τ c)) hJ,integral_const_mul,hzero,mul_zero,zero_sub]
  rwa [he,neg_pos] at hInt

end Chord
