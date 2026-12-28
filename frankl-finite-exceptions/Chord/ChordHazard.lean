module

public import Chord.ChordAdjacentTangent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Set

namespace Chord

theorem quotaSlope_continuous (n k : ℕ) : Continuous (quotaSlope n k) := by
  unfold quotaSlope binomialSlope
  fun_prop

theorem quotaSlope_pos {n k : ℕ} (hk : k ≤ n) {x : ℝ} (hx : 0 < x) (hd : x < (n+1 : ℕ)) :
    0 < quotaSlope n k x := by
  have hdn : 0 < ((n+1 : ℕ) : ℝ) := hx.trans hd
  unfold quotaSlope binomialSlope
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos (div_pos hx hdn) _))
    (pow_pos (sub_pos.mpr ((div_lt_one hdn).mpr hd)) _)

theorem quotaGap_difference_eq_integral {n k : ℕ} (hk : k ≤ n) (p a b : ℝ) :
    (∫ x in a..b, quotaSlope n k x) = quotaGap n k p b-quotaGap n k p a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_quotaGap hk p x)
    ((quotaSlope_continuous n k).intervalIntegrable _ _)

theorem quotaSlope_log_derivative {n k : ℕ} (hk : k ≤ n) {x : ℝ}
    (hx : 0 < x) (hd : x < (n+1 : ℕ)) :
    (k : ℝ)/x - (n-k : ℕ)/((n+1 : ℕ)-x) =
      ((k : ℝ)*(n+1 : ℕ)-(n : ℝ)*x)/(x*((n+1 : ℕ)-x)) := by
  rw [Nat.cast_sub hk]
  field_simp [(sub_pos.mpr hd).ne', hx.ne']
  ring

theorem quotaSlope_mono_before_mode {n k : ℕ} (hk : k ≤ n) {a b : ℝ}
    (ha : 0 < a) (hb : b < (n+1 : ℕ)) (hm : (n : ℝ)*b ≤ (k : ℝ)*(n+1 : ℕ)) :
    MonotoneOn (quotaSlope n k) (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (quotaSlope_continuous n k).continuousOn
  · rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_quotaSlope (ha.trans hx.1) (hx.2.trans hb)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx₀ := ha.trans hx.1
    have hx₁ := hx.2.trans hb
    rw [(hasDerivAt_quotaSlope (n := n) (k := k) hx₀ hx₁).deriv,
      quotaSlope_log_derivative hk hx₀ hx₁]
    have h := mul_le_mul_of_nonneg_left hx.2.le (Nat.cast_nonneg (α := ℝ) n)
    exact mul_nonneg (quotaSlope_pos hk hx₀ hx₁).le
      (div_nonneg (sub_nonneg.mpr (h.trans hm)) (mul_nonneg hx₀.le (sub_nonneg.mpr hx₁.le)))

noncomputable def quotaExcessRatio (n k : ℕ) (p x : ℝ) : ℝ :=
  quotaGap n k p x / quotaSlope n k x

theorem hasDerivAt_quotaExcessRatio {n k : ℕ} (hk : k ≤ n) (p : ℝ) {x : ℝ}
    (hx : 0 < x) (hd : x < (n+1 : ℕ)) :
    HasDerivAt (quotaExcessRatio n k p)
      (1 - quotaExcessRatio n k p x*((k : ℝ)/x - (n-k : ℕ)/((n+1 : ℕ)-x))) x := by
  have hL := (quotaSlope_pos hk hx hd).ne'
  have h := (hasDerivAt_quotaGap hk p x).div (hasDerivAt_quotaSlope hx hd) hL
  convert h using 1
  · rfl
  · unfold quotaExcessRatio
    field_simp [hL]

theorem quotaExcessRatio_le_sub_before_mode {n k : ℕ} (hk : k ≤ n) {u x : ℝ}
    (hu : 0 < u) (hux : u ≤ x) (hx : x < (n+1 : ℕ))
    (hm : (n : ℝ)*x ≤ (k : ℝ)*(n+1 : ℕ)) :
    quotaExcessRatio n k (binCDF (n+1) k (u/(n+1 : ℕ))) x ≤ x-u := by
  let p := binCDF (n+1) k (u/(n+1 : ℕ))
  have hL := quotaSlope_pos hk (hu.trans_le hux) hx
  have hmono := quotaSlope_mono_before_mode hk hu hx hm
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hux ((quotaSlope_continuous n k).intervalIntegrable u x)
    (continuous_const.intervalIntegrable u x) (fun t ht =>
      hmono ht ⟨hux,le_rfl⟩ ht.2)
  change (∫ t in u..x, quotaSlope n k t) ≤ ∫ _t in u..x, quotaSlope n k x at hbound
  rw [quotaGap_difference_eq_integral hk p, intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hp : quotaGap n k p u = 0 := sub_self _
  rw [hp, sub_zero] at hbound
  exact (div_le_iff₀ hL).mpr hbound

end Chord
