module

public import Chord.ChordKernelCondition

@[expose] public section

/-! Endpoint odds for the two-variance comparison of the chord tilt
ratio. Moving the mean upward at fixed deficit lowers the ratio. -/

open MeasureTheory Set

namespace Chord

theorem chordTiltRatio_antitone_mean {d : ℕ} (hd : 0 < d)
    {a m δ v : ℝ} (ha : 0 < a) (ham : a ≤ m) (hm : m < 1)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) :
    chordTiltRatio d m δ v ≤ chordTiltRatio d a δ v := by
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hm₀ := ha.trans_le ham
  have ha₁ := ham.trans_lt hm
  have hr (q : ℝ) (hq : 0 < q) : q+δ-1 < ((d+1 : ℕ) : ℝ)*q := by
    have h := mul_pos hd₀ hq
    push_cast
    linarith only [h,hδ.2]
  have hr' (q : ℝ) (hq : 0 < q) : q+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*q := by
    have h := mul_pos hd₀ hq
    push_cast
    linarith only [h,hδ.1]
  have hplus := halfJ_mono_kernel_variance hd.ne' (sub_nonneg.mpr hm.le)
    (sub_le_sub_left ham 1) (by linarith only [hδ.1] : 1-δ ≤ 1) hv le_rfl
    (hr' _ (sub_pos.mpr hm)) (hr' _ (sub_pos.mpr ha₁))
  have hneg := halfJ_mono_kernel_variance hd.ne' ha.le ham hδ.2 hv le_rfl (hr _ ha) (hr _ hm₀)
  have hN := halfJ_pos ha.le hv (hr _ ha)
  have hP := halfJ_pos (sub_nonneg.mpr hm.le) hv (hr' _ (sub_pos.mpr hm))
  unfold chordTiltRatio
  exact (div_le_div_of_nonneg_left hP.le hN hneg).trans (div_le_div_of_nonneg_right hplus hN.le)

theorem chordTiltRatio_eq_binomialOdds {n k : ℕ} (hk : k ≤ n) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) :
    chordTiltRatio (n+1) a ((n+1 : ℕ)*a-k) (a*(1-a)) =
      binCDF (n+1) k a/(1-binCDF (n+1) k a) := by
  have hd : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hL : 0 < binomialSlope n k a := by
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos ha _))
      (pow_pos (sub_pos.mpr ha') _)
  obtain ⟨hP,hN⟩ := binCDF_eq_halfJ hk ha ha'
  have h := congrArg₂ (· / ·) hP hN
  rw [div_div_div_cancel_right₀ hL.ne',mul_div_mul_left _ _ hd.ne'] at h
  exact h.symm

theorem chordOdds_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1) :
    p/(1-p) ≤ q/(1-q) :=
  (div_le_div_of_nonneg_left hp (sub_pos.mpr hq) (sub_le_sub_left hpq 1)).trans
    (div_le_div_of_nonneg_right hpq (sub_nonneg.mpr hq.le))

theorem chordTiltRatio_le_of_variance_between {d : ℕ} {m δ a b c p : ℝ}
    (hd : 0 < d) (hm₀ : 0 < m) (hm₁ : m < 1)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hδ' : (2-m)/3 ≤ δ)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hA : chordTiltRatio d m δ a ≤ p/(1-p)) (hC : chordTiltRatio d m δ c ≤ p/(1-p)) :
    chordTiltRatio d m δ b ≤ p/(1-p) := by
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr (q : ℝ) (hq : 0 < q) : q+δ-1 < ((d+1 : ℕ) : ℝ)*q := by
    have h := mul_pos hd₀ hq
    push_cast
    linarith only [h,hδ.2]
  have hr' (q : ℝ) (hq : 0 < q) : q+(1-δ)-1 < ((d+1 : ℕ) : ℝ)*q := by
    have h := mul_pos hd₀ hq
    push_cast
    linarith only [h,hδ.1]
  exact (J_ratio_endpoint hm₀ hm₁ ha hab hbc hδ' (hr' _ (sub_pos.mpr hm₁)) (hr _ hm₀)).trans
    (max_le hA hC)

end Chord
