module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace SeparableBalls
open MeasureTheory Set

lemma bounded_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, x ∉ Icc a b → f x = 0) :
    (∫ x in a..b, f x) = ∫ x, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf]

lemma vertical {f g : ℝ → ℝ} {D k : ℝ} (hD : 2 ≤ D) (hf : Integrable f)
    (hg : Integrable g) (hn : ∀ t, t ≠ 1 → 0 ≤ f t)
    (hs : ∀ t, t ∉ Icc (-1:ℝ) 1 → g t = 0)
    (hp : ∀ t ∈ Ioo (0:ℝ) 1, 2*k ≤ f t + f (D-t) + (g t + g (0-t))) :
    2*k ≤ (∫ t, f t) + ∫ t, g t := by
  have hnn : 0 ≤ᵐ[volume] f := by
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 1 by simp [Filter.Eventually, mem_ae_iff]] with t ht
    exact hn t ht
  have hi : IntervalIntegrable (fun t => f (D-t)) volume 0 1 := by
    simpa using (hf.intervalIntegrable (a := D-0) (b := D-1)).comp_sub_left D
  have hj : IntervalIntegrable (fun t => g (0-t)) volume 0 1 := by
    simpa using (hg.intervalIntegrable (a := 0) (b := -1)).comp_sub_left 0
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_const (c := 2*k)) ((hf.intervalIntegrable.add hi).add
      (hg.intervalIntegrable.add hj)) hp
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hf.intervalIntegrable.add hi) (hg.intervalIntegrable.add hj),
    intervalIntegral.integral_add hf.intervalIntegrable hi,
    intervalIntegral.integral_add hg.intervalIntegrable hj,
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left,
    sub_zero, sub_zero, zero_sub, sub_zero, one_smul] at h
  have hmid : 0 ≤ ∫ t in (1:ℝ)..D-1, f t := by
    rw [intervalIntegral.integral_of_le (by linarith : 1 ≤ D-1)]
    exact integral_nonneg_of_ae (ae_restrict_of_ae hnn)
  have hall : (∫ t in (0:ℝ)..D, f t) ≤ ∫ t, f t := by
    rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ D)]
    exact setIntegral_le_integral hf hnn
  have adj (u : ℝ → ℝ) (hu : Integrable u) (a b c : ℝ) :
      (∫ t in a..b, u t) + (∫ t in b..c, u t) = ∫ t in a..c, u t :=
    intervalIntegral.integral_add_adjacent_intervals hu.intervalIntegrable hu.intervalIntegrable
  linarith [adj f hf 0 1 (D-1), adj f hf 0 (D-1) D, adj g hg (-1) 0 1,
    bounded_integral (by norm_num : (-1:ℝ) ≤ 1) hs]

end SeparableBalls
