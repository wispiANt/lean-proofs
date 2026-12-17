module
public import YoungCube.Defs
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Real
open scoped ENNReal
namespace YoungCube

def flat (p : ℝ≥0∞) := (2 : ℝ) ^ (2 / p.toReal)

theorem flat_pos (p : ℝ≥0∞) : 0 < flat p := by unfold flat; positivity

theorem pair_flat (p : ℝ≥0∞) : pairSq p 1 1 = flat p := by
  by_cases ht : p = ⊤ <;> norm_num [pairSq, flat, ht]

theorem pair_comm (p : ℝ≥0∞) (a b : ℝ) : pairSq p a b = pairSq p b a := by
  simp [pairSq, max_comm, add_comm]

theorem pair_nn {a b : ℝ} (p : ℝ≥0∞) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ pairSq p a b := by
  unfold pairSq
  split <;> positivity

theorem pair_one (a b : ℝ) : pairSq 1 a b = (a+b)^2 := by
  norm_num [pairSq]

theorem pair_zero {p : ℝ≥0∞} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) : pairSq p a 0 = a^2 := by
  by_cases ht : p = ⊤
  · simp [pairSq, ht, max_eq_left ha]
  have hr := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  rw [pairSq, ite_eq_right ht, zero_rpow hr.ne', add_zero, ← rpow_mul ha,
    mul_div_cancel₀ _ hr.ne']
  norm_num

theorem flat_ge_iff {p : ℝ≥0∞} (hp : 1 ≤ p) : 2 ≤ flat p ↔ p ≤ 2 := by
  by_cases ht : p = ⊤
  · norm_num [flat, ht]
  have hr := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  have h := rpow_le_rpow_left_iff (x := (2 : ℝ)) (y := 1) (z := 2 / p.toReal) (by norm_num)
  rw [rpow_one, le_div_iff₀ hr, one_mul] at h
  simpa [flat] using h.trans (by simpa using ENNReal.toReal_le_toReal ht (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))

private theorem sq_half {a : ℝ} (ha : 0 ≤ a) (r : ℝ) : (a^2)^(r/2) = a^r := by
  rw [← rpow_natCast_mul ha]
  push_cast
  ring_nf

private theorem undo_half {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) : (a^(r/2))^(2/r) = a := by
  rw [← rpow_mul ha, show r/2*(2/r) = 1 by field_simp, rpow_one]

theorem pair_small {p : ℝ≥0∞} (hp : 1 ≤ p) (hp2 : p ≤ 2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2+b^2 ≤ pairSq p a b := by
  have ht : p ≠ ⊤ := (hp2.trans_lt (by simp)).ne
  have hr := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' ht
  have h2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) hp2
  have h := Real.rpow_add_le_add_rpow (sq_nonneg a) (sq_nonneg b)
    (by positivity : 0 ≤ p.toReal / 2) (by linarith)
  rw [sq_half ha, sq_half hb] at h
  have H := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 2 / p.toReal)
  rw [undo_half (by positivity) hr] at H
  simpa [pairSq, ht] using H

theorem pair_large {p : ℝ≥0∞} (hp : 2 ≤ p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : flat p * ((a^2+b^2)/2) ≤ pairSq p a b := by
  by_cases ht : p = ⊤
  · simp [pairSq, flat, ht]
    nlinarith [sq_le_sq₀ ha (ha.trans (le_max_left a b)) |>.mpr (le_max_left a b),
      sq_le_sq₀ hb (hb.trans (le_max_right a b)) |>.mpr (le_max_right a b)]
  have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
  have hr0 : 0 < p.toReal := by linarith
  have hc := convexOn_rpow (p := p.toReal / 2) (by linarith)
  have h := hc.2 (show a^2 ∈ Set.Ici (0:ℝ) from sq_nonneg _)
    (show b^2 ∈ Set.Ici (0:ℝ) from sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, sq_half ha, sq_half hb] at h
  rw [show 1/2*a^2+1/2*b^2 = (a^2+b^2)/2 by ring] at h
  have h' : 2 * ((a^2+b^2)/2)^(p.toReal/2) ≤ a^p.toReal + b^p.toReal := by linarith
  have H := Real.rpow_le_rpow (by positivity) h' (by positivity : 0 ≤ 2 / p.toReal)
  rw [Real.mul_rpow (by norm_num) (by positivity), undo_half (by positivity) hr0] at H
  simpa [pairSq, flat, ht] using H

end YoungCube
