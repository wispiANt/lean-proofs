module

public import Chord.RatioCrossings

@[expose] public section

open MeasureTheory Set

namespace Chord

private theorem ratioWeight_pos (m : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 < ratioWeight m a t := by
  unfold ratioWeight
  positivity

private theorem ratioWeight_ratio_eq (m : ℕ) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ratioWeight m b t/ratioWeight m a t = ((1+a*t)/(1+b*t))^(m+1) := by
  have hA : 0 < 1+a*t := by positivity
  have hB : 0 < 1+b*t := by positivity
  unfold ratioWeight
  rw [div_pow]
  field_simp [hA.ne',hB.ne']

theorem ratioWeight_ratio_strictAntiOn (m : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    StrictAntiOn (fun t => ratioWeight m b t/ratioWeight m a t) (Ici 0) := by
  have hb := ha.trans hab.le
  intro s hs t ht hst
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  dsimp only
  rw [ratioWeight_ratio_eq m ha hb hs,ratioWeight_ratio_eq m ha hb ht]
  have hS : 0 < 1+b*s := by positivity
  have hT : 0 < 1+b*t := by positivity
  have he : (1+a*t)/(1+b*t) < (1+a*s)/(1+b*s) := by
    apply (div_lt_div_iff₀ hT hS).mpr
    nlinarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hst)]
  exact pow_lt_pow_left₀ he (by positivity) (by omega)

theorem weighted_integrals_one_crossing (m : ℕ) {a b l : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hl : 0 ≤ l)
    (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : ∀ t > 0, (t-l)*q t ≤ 0)
    (hIA : IntegrableOn (fun t => ratioWeight m a t*q t) (Ioi 0) μ)
    (hIB : IntegrableOn (fun t => ratioWeight m b t*q t) (Ioi 0) μ) :
    (ratioWeight m b l/ratioWeight m a l)*(∫ t in Ioi 0, ratioWeight m a t*q t ∂μ) ≤
      (∫ t in Ioi 0, ratioWeight m b t*q t ∂μ) := by
  let r := ratioWeight m b l/ratioWeight m a l
  have hanti := (ratioWeight_ratio_strictAntiOn m ha hab).antitoneOn
  have he (t : ℝ) (ht : t ∈ Ioi 0) :
      r*(ratioWeight m a t*q t) ≤ ratioWeight m b t*q t := by
    have ht' : 0 ≤ t := ht.le
    have hpos := ratioWeight_pos m ha ht'
    rcases lt_trichotomy t l with h | rfl | h
    · have H := hanti ht' hl h.le
      have hQ := nonneg_of_mul_nonpos_right (hq t ht) (sub_neg.mpr h)
      have hB := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos).mp H) hQ
      simpa only [mul_assoc] using hB
    · dsimp only [r]
      rw [← mul_assoc,div_mul_cancel₀ _ hpos.ne']
    · have H := hanti hl ht' h.le
      have hQ := nonpos_of_mul_nonpos_right (hq t ht) (sub_pos.mpr h)
      have hB := mul_le_mul_of_nonpos_right ((div_le_iff₀ hpos).mp H) hQ
      simpa only [mul_assoc] using hB
  have h := setIntegral_mono_on (hIA.const_mul r) hIB measurableSet_Ioi he
  rwa [integral_const_mul] at h

end Chord
