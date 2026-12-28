module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! The local logarithmic ratio estimate at the sparse split scale in §3.1. -/

namespace Diffuse

private theorem log_one_add_linear_error {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hneg : |-u| < 1 := by rw [abs_neg]; linarith
  have ht := Real.abs_log_sub_add_sum_range_le hneg 1
  simp [abs_neg, sub_neg_eq_add, sq_abs] at ht
  rw [sub_eq_add_neg, add_comm]
  refine ht.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg u)
  nlinarith

private theorem log_step_error {h a t : ℝ} (hh : 0 < h) (ha : h / 3 ≤ a)
    (ht : |t| ≤ h / 6) :
    |Real.log (a + t) - Real.log a - t / a| ≤ 18 * t ^ 2 / h ^ 2 := by
  have ha₀ : 0 < a := by linarith
  have hat : 0 < a + t := by linarith [neg_abs_le t]
  have hu : |t / a| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos ha₀, div_le_iff₀ ha₀]
    linarith
  rw [← Real.log_div hat.ne' ha₀.ne', add_div, div_self ha₀.ne']
  apply (log_one_add_linear_error hu).trans
  simp only [div_pow, ← mul_div_assoc]
  rw [div_le_div_iff₀ (sq_pos_of_pos ha₀) (sq_pos_of_pos hh)]
  have h2 : h ^ 2 ≤ 9 * a ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ 3 * a - h by linarith) (show 0 ≤ 3 * a + h by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg t)]

private theorem split_error_sum {h x a b c d u v : ℝ} (hh : 12 ≤ h)
    (ha : |a| ≤ 18 * x ^ 2 / h ^ 2) (hb : |b| ≤ 18 * x ^ 2 / h ^ 2)
    (hc : |c| ≤ 18 * (x + 1) ^ 2 / h ^ 2) (hd : |d| ≤ 18 * (x + 1) ^ 2 / h ^ 2)
    (hu : u ≤ 3 / h) (hv : v ≤ 3 / h) (hu₀ : 0 ≤ u) (hv₀ : 0 ≤ v) :
    |(a + b) - (c + d) - (u + v)| ≤ 128 * (1 / h + x ^ 2 / h ^ 2) := by
  have hh₀ : 0 < h := by linarith
  have hconst : 72 / h ^ 2 ≤ 6 / h := by
    rw [div_le_div_iff₀ (by positivity : 0 < h ^ 2) hh₀]
    nlinarith [mul_nonneg (sub_nonneg.2 hh) hh₀.le]
  have hsq : (x + 1) ^ 2 / h ^ 2 ≤ 2 * (x ^ 2 / h ^ 2) + 2 / h ^ 2 := by
    rw [show 2 * (x ^ 2 / h ^ 2) + 2 / h ^ 2 = (2 * x ^ 2 + 2) / h ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x - 1)]) (by positivity)
  have hbase : 36 * (x + 1) ^ 2 / h ^ 2 ≤ 72 * (x ^ 2 / h ^ 2) + 6 / h := by
    have hscaled := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 36)
    calc
      _ ≤ 72 * (x ^ 2 / h ^ 2) + 72 / h ^ 2 := by
        convert hscaled using 1 <;> ring
      _ ≤ _ := add_le_add_right hconst _
  have hab := (abs_add_le a b).trans (add_le_add ha hb)
  have hcd := (abs_add_le c d).trans (add_le_add hc hd)
  have huv : |u + v| ≤ 3 / h + 3 / h := by rw [abs_of_nonneg (add_nonneg hu₀ hv₀)]; exact add_le_add hu hv
  have habcd : |a + b - (c + d)| ≤ |a + b| + |c + d| := by
    calc
      _ = |a + b + -(c + d)| := by rw [sub_eq_add_neg]
      _ ≤ |a + b| + |-(c + d)| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have htriangle : |(a + b) - (c + d) - (u + v)| ≤ (|a + b| + |c + d|) + |u + v| := by
    have h := abs_add_le (a + b - (c + d)) (-(u + v))
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans (add_le_add habcd le_rfl)
  have hd' : 18 * (x + 1) ^ 2 / h ^ 2 + 18 * (x + 1) ^ 2 / h ^ 2 ≤
      72 * (x ^ 2 / h ^ 2) + 6 / h := by
    convert hbase using 1 ; ring
  refine htriangle.trans ((add_le_add (add_le_add hab (hcd.trans hd')) huv).trans ?_)
  have hq : 0 ≤ x ^ 2 / h ^ 2 := by positivity
  have hp : 0 ≤ 1 / h := by positivity
  linear_combination 20 * hq + 116 * hp

/-- A dimension-free error bound for the central neighbouring-atom ratio.
The four terms are the four cells of the hypergeometric table at its mean. -/
theorem split_log_ratio_error {h A B C D x : ℝ} (hh : 12 ≤ h)
    (hA : h / 3 ≤ A) (hB : h / 3 ≤ B) (hC : h / 3 ≤ C) (hD : h / 3 ≤ D)
    (hbalance : A * B = C * D) (hx : |x| ≤ h / 12) :
    |Real.log (((A - x) * (B - x)) / ((C + x + 1) * (D + x + 1))) +
      x * (1 / A + 1 / B + 1 / C + 1 / D)| ≤ 128 * (1 / h + x ^ 2 / h ^ 2) := by
  have hh₀ : 0 < h := by linarith
  have hx₁ : |x + 1| ≤ h / 6 :=
    (abs_add_le x 1).trans (by rw [abs_one]; linarith)
  have hleft : |(-x)| ≤ h / 6 := by rw [abs_neg]; linarith
  have ha := log_step_error hh₀ hA hleft
  have hb := log_step_error hh₀ hB hleft
  have hc := log_step_error hh₀ hC hx₁
  have hd := log_step_error hh₀ hD hx₁
  have hlog : Real.log A + Real.log B = Real.log C + Real.log D := by
    rw [← Real.log_mul (by linarith : A ≠ 0) (by linarith : B ≠ 0),
        ← Real.log_mul (by linarith : C ≠ 0) (by linarith : D ≠ 0), hbalance]
  have hAx : 0 < A - x := by linarith [le_abs_self x]
  have hBx : 0 < B - x := by linarith [le_abs_self x]
  have hCx : 0 < C + x + 1 := by linarith [neg_abs_le x]
  have hDx : 0 < D + x + 1 := by linarith [neg_abs_le x]
  rw [Real.log_div (mul_pos hAx hBx).ne' (mul_pos hCx hDx).ne',
    Real.log_mul hAx.ne' hBx.ne', Real.log_mul hCx.ne' hDx.ne']
  have hi (a : ℝ) (ha : h / 3 ≤ a) : 1 / a ≤ 3 / h := by
    rw [div_le_div_iff₀ (by linarith : 0 < a) hh₀]
    linarith
  rw [add_assoc C x 1, add_assoc D x 1]
  let aerr := Real.log (A - x) - Real.log A + x / A
  let berr := Real.log (B - x) - Real.log B + x / B
  let cerr := Real.log (C + (x + 1)) - Real.log C - (x + 1) / C
  let derr := Real.log (D + (x + 1)) - Real.log D - (x + 1) / D
  have heq : Real.log (A - x) + Real.log (B - x) -
      (Real.log (C + (x + 1)) + Real.log (D + (x + 1))) +
      x * (1 / A + 1 / B + 1 / C + 1 / D) =
      (aerr + berr) - (cerr + derr) - (1 / C + 1 / D) := by
    dsimp [aerr, berr, cerr, derr]
    linear_combination hlog
  rw [heq]
  have ha' : |aerr| ≤ 18 * x ^ 2 / h ^ 2 := by simpa [aerr, sub_eq_add_neg, neg_div] using ha
  have hb' : |berr| ≤ 18 * x ^ 2 / h ^ 2 := by simpa [berr, sub_eq_add_neg, neg_div] using hb
  exact split_error_sum hh ha' hb' hc hd (hi C hC) (hi D hD)
    (one_div_nonneg.2 (by linarith : 0 ≤ C)) (one_div_nonneg.2 (by linarith : 0 ≤ D))

/-- The preceding estimate with the cells of a balanced sampling split
substituted. The inverse-variance term is at the sample-count scale. -/
theorem balanced_split_log_ratio_error {l h s x : ℝ} (hh : 12 ≤ h) (hhl : h ≤ l / 2)
    (hsl : l / 3 ≤ s) (hsu : s ≤ 2 * l / 3) (hx : |x| ≤ h / 12) :
    let A := h * (l - s) / l
    let B := s * (l - h) / l
    let C := h * s / l
    let D := (l - h) * (l - s) / l
    let variance := h * (l - h) * s * (l - s) / l ^ 3
    |Real.log (((A - x) * (B - x)) / ((C + x + 1) * (D + x + 1))) + x / variance| ≤
      128 * (1 / h + x ^ 2 / h ^ 2) := by
  intro A B C D variance
  have hl : 0 < l := by linarith
  have hh₀ : 0 < h := by linarith
  have hs₀ : 0 < s := by linarith
  have hls : 0 < l - s := by linarith
  have hlh : 0 < l - h := by linarith
  have hA : h / 3 ≤ A := by
    dsimp only [A]
    rw [le_div_iff₀ hl]
    nlinarith [mul_nonneg hh₀.le (show 0 ≤ 2*l - 3*s by linarith)]
  have hC : h / 3 ≤ C := by
    dsimp only [C]
    rw [le_div_iff₀ hl]
    nlinarith [mul_nonneg hh₀.le (show 0 ≤ 3*s - l by linarith)]
  have hB : h / 3 ≤ B := hC.trans (by
    dsimp only [B, C]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hs₀.le (show 0 ≤ l - 2*h by linarith)]) hl.le)
  have hD : h / 3 ≤ D := hA.trans (by
    dsimp only [D, A]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hls.le (show 0 ≤ l - 2*h by linarith)]) hl.le)
  have hbalance : A * B = C * D := by dsimp only [A, B, C, D]; ring
  have hinv : x / variance = x * (1 / A + 1 / B + 1 / C + 1 / D) := by
    dsimp only [A, B, C, D, variance]
    field_simp [hl.ne', hs₀.ne', hls.ne', hlh.ne', hh₀.ne']
    ring
  rw [hinv]
  exact split_log_ratio_error hh hA hB hC hD hbalance hx

end Diffuse
