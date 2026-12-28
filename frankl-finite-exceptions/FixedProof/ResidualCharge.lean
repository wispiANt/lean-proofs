module

public import FixedProof.Band

@[expose] public section

open scoped Classical

namespace Curved

/-- The truncated directional defect pays for every crossed layer beyond the
variation margin. The distance condition is the one-scale window used in R62. -/
theorem r62_crossed_charge {b D j Z Z₀ U ell Δ P c₀ a : ℝ} {f : Prop}
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hell : 0 ≤ ell) (hU : 0 ≤ U)
    (hΔ : 0 < Δ) (hP : 0 < P) (scale : c₀ ≤ Δ * P)
    (offset : a / Δ = Z - j + ell) (variation : |Z - Z₀| ≤ U)
    (far : 2 * (U + ell + 1) ≤ |j - Z₀|) (near : |j - Z₀| ≤ P)
    (crossed : ¬ (accept b D (j - Z) f ↔ j ≤ Z₀)) :
    let charge := if ¬ (f ↔ 0 ≤ a) then min |a| 1 else 0
    min (c₀ / 2) 1 * (|j - Z₀| / P) ≤ charge := by
  classical
  let d := |j - Z₀|
  have d0 : 0 ≤ d := abs_nonneg _
  have dp : 0 < d := by dsimp [d]; linarith only [far, hU, hell]
  have eq := (div_eq_iff hΔ.ne').mp offset
  have key : d / 2 * Δ ≤ |a| ∧ ¬ (f ↔ 0 ≤ a) := by
    obtain ⟨member, s⟩ | ⟨absent, s⟩ := r62_layer_defect hb hD hell hU variation far crossed
    · change Z - j + ell ≤ -d / 2 at s
      have ha : a < 0 := by
        rw [eq]
        exact mul_neg_of_neg_of_pos (by linarith only [s, dp]) hΔ
      refine ⟨?_, fun h => (not_le_of_gt ha) (h.mp member)⟩
      rw [abs_of_neg ha, eq]
      nlinarith only [mul_le_mul_of_nonneg_right s hΔ.le]
    · change d / 2 ≤ Z - j + ell at s
      have ha : 0 ≤ a := by
        rw [eq]
        exact mul_nonneg (by linarith only [s, d0]) hΔ.le
      refine ⟨?_, fun h => absent (h.mpr ha)⟩
      rw [abs_of_nonneg ha, eq]
      exact mul_le_mul_of_nonneg_right s hΔ.le
  rw [ite_eq_left key.2]
  have cmp : (c₀ / 2) * (d / P) ≤ |a| := by
    refine le_trans ?_ key.1
    rw [← mul_div_assoc, div_le_iff₀ hP]
    nlinarith only [mul_le_mul_of_nonneg_right scale d0]
  apply le_min
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg d0 hP.le)).trans cmp
  · have dd : d / P ≤ 1 := (div_le_one hP).mpr near
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg d0 hP.le)).trans_eq
      (one_mul _)).trans dd

end Curved
