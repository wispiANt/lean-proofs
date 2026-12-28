module

public import Chord.PackedCenteredEnclosures

@[expose] public section

/-! Exact bounds on the entire functions provide rational magnitude
metadata without an additional packed comparison for each input. -/

open Set MeasureTheory

namespace Chord

theorem dampedMoment_bounds (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ dampedMoment k z ∧ dampedMoment k z ≤ 1/(k+1 : ℕ) := by
  unfold dampedMoment
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 ≤ t^k*Real.exp (-z*t) ∧ t^k*Real.exp (-z*t) ≤ t^k := by
    exact ⟨mul_nonneg (pow_nonneg ht.1 _) (Real.exp_pos _).le,
      mul_le_of_le_one_right (pow_nonneg ht.1 _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht.1))⟩
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun t ht => (h t ht).1)
  · have hi : Continuous (fun t : ℝ => t^k*Real.exp (-z*t)) := by fun_prop
    have hT := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hi.intervalIntegrable _ _) ((continuous_id.pow k).intervalIntegrable _ _)
      (fun t ht => (h t ht).2)
    simpa [integral_pow,Nat.cast_succ] using hT

namespace Packing.PackedRationalRectangle

theorem enclosure_of_actual_bound {p : PackedRationalRectangle} {X Y value : ℝ} {M e : ℚ}
    (hP : 0 < p.denominator) (hM : |value| ≤ M) (hError : |value-p.value X Y| ≤ (e : ℝ)) :
    (⟨p,M+e,e⟩ : Enclosure).ValidAt 1 X Y value := by
  refine ⟨hP,?_,?_,?_⟩
  · rw [Rat.cast_add]
    have hE : |p.value X Y-value| ≤ (e : ℝ) := by rwa [abs_sub_comm]
    have hh := (abs_sub_le (p.value X Y) value 0).trans
      (add_le_add hE (by simpa only [sub_zero] using hM))
    simpa only [sub_zero,add_comm] using hh
  · exact_mod_cast (abs_nonneg _).trans hError
  · simpa only [one_mul] using hError

theorem dampedMoment_enclosure_of_remainder {p : PackedRationalRectangle} (k : ℕ) {X Y z : ℝ} {e : ℚ}
    (hP : 0 < p.denominator) (hz : 0 ≤ z)
    (hError : |dampedMoment k z-p.value X Y| ≤ (e : ℝ)) :
    (⟨p,1/(k+1 : ℕ)+e,e⟩ : Enclosure).ValidAt 1 X Y (dampedMoment k z) := by
  apply enclosure_of_actual_bound hP _ hError
  have h := dampedMoment_bounds k hz
  rw [abs_of_nonneg h.1,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  exact h.2

theorem exp_neg_enclosure_of_remainder {p : PackedRationalRectangle} {X Y z : ℝ} {e : ℚ}
    (hP : 0 < p.denominator) (hz : 0 ≤ z)
    (hError : |Real.exp (-z)-p.value X Y| ≤ (e : ℝ)) :
    (⟨p,1+e,e⟩ : Enclosure).ValidAt 1 X Y (Real.exp (-z)) := by
  apply enclosure_of_actual_bound hP _ hError
  rw [Rat.cast_one,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)

end Packing.PackedRationalRectangle
end Chord
