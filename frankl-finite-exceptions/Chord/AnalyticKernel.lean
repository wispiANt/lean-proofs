module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set

namespace Chord.AnalyticKernel

noncomputable def integrand (μ r : ℝ) : ℝ := Real.exp (-μ * r) * (Real.exp r - 1)

noncomputable def g (μ s : ℝ) : ℝ := ∫ r in 0..s, integrand μ r

noncomputable def g₁ (μ s : ℝ) : ℝ := ∫ r in 0..s, r * integrand μ r

private theorem integrand_continuous (μ : ℝ) : Continuous (integrand μ) := by
  unfold integrand
  fun_prop

theorem hasDerivAt_g (μ s : ℝ) : HasDerivAt (g μ) (integrand μ s) s :=
  let h := integrand_continuous μ
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem integrand_pos (μ : ℝ) {s : ℝ} (hs : 0 < s) : 0 < integrand μ s := by
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs))

private theorem integrand_neg (μ : ℝ) {s : ℝ} (hs : s < 0) : integrand μ s < 0 := by
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr (Real.exp_lt_one_iff.mpr hs))

theorem g_pos (μ : ℝ) {s : ℝ} (hs : s ≠ 0) : 0 < g μ s := by
  rcases lt_or_gt_of_ne hs with h | h
  · unfold g
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_pos h (integrand_continuous μ).neg.continuousOn ?_ ?_
    · intro r hr
      rcases hr.2.lt_or_eq with hlt | he
      · exact neg_nonneg.mpr (integrand_neg μ hlt).le
      · simp [he, integrand]
    · refine ⟨s, ⟨le_rfl, h.le⟩, neg_pos.mpr (integrand_neg μ h)⟩
  · refine intervalIntegral.integral_pos h (integrand_continuous μ).continuousOn ?_ ?_
    · exact fun r hr => (integrand_pos μ hr.1).le
    · exact ⟨s, ⟨h.le, le_rfl⟩, integrand_pos μ h⟩

private theorem weighted_integrand_pos (μ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    0 < r * integrand μ r := by
  rcases lt_or_gt_of_ne hr with h | h
  · exact mul_pos_of_neg_of_neg h (integrand_neg μ h)
  · exact mul_pos h (integrand_pos μ h)

private theorem weighted_integral_pos (μ : ℝ) {a b : ℝ} (hab : a < b)
    {r : ℝ} (hr : r ∈ Icc a b) (hn : r ≠ 0) : 0 < ∫ t in a..b, t * integrand μ t := by
  refine intervalIntegral.integral_pos hab (continuous_id.mul (integrand_continuous μ)).continuousOn
    ?_ ⟨r, hr, weighted_integrand_pos μ hn⟩
  intro t _
  by_cases h : t = 0
  · simp [h]
  · exact (weighted_integrand_pos μ h).le

/-- The averaging term in (8) is strictly positive at every nonzero s. -/
theorem g₁_over_sg_pos (μ : ℝ) {s : ℝ} (hs : s ≠ 0) : 0 < g₁ μ s / (s * g μ s) := by
  have hg := g_pos μ hs
  rcases lt_or_gt_of_ne hs with h | h
  · have hneg : g₁ μ s < 0 := by
      unfold g₁
      rw [intervalIntegral.integral_symm, neg_lt_zero]
      exact weighted_integral_pos μ h ⟨le_rfl, h.le⟩ hs
    exact div_pos_of_neg_of_neg hneg (mul_neg_of_neg_of_pos h hg)
  · exact div_pos (weighted_integral_pos μ h ⟨h.le, le_rfl⟩ hs) (mul_pos h hg)

private theorem integrand_eq (μ r : ℝ) :
    integrand μ r = Real.exp ((1 - μ) * r) - Real.exp (-μ * r) := by
  unfold integrand
  rw [mul_sub, mul_one, ← Real.exp_add]
  congr 2
  ring

theorem g_eq_exp_integrals (μ s : ℝ) :
    g μ s = (∫ r in 0..s, Real.exp ((1 - μ) * r)) -
      (∫ r in 0..s, Real.exp (-μ * r)) := by
  simp only [g, integrand_eq]
  have hf : Continuous (fun r : ℝ => Real.exp ((1 - μ) * r)) := by fun_prop
  have hg : Continuous (fun r : ℝ => Real.exp (-μ * r)) := by fun_prop
  exact intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem exp_integral {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    (∫ r in 0..s, Real.exp (a * r)) = (Real.exp (a * s) - 1) / a := by
  have hd (r : ℝ) : HasDerivAt (fun x => Real.exp (a * x) / a) (Real.exp (a * r)) r := by
    have h := (((hasDerivAt_id r).const_mul a).exp).div_const a
    simpa [id, mul_comm, ha, mul_div_cancel_right₀] using h
  have hcont : Continuous (fun r : ℝ => Real.exp (a * r)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (hcont.intervalIntegrable _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

end Chord.AnalyticKernel
