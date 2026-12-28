module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace Chord.AnalyticKernel

noncomputable def meanSlopeScaleTerm (g A B V h : ℝ) : ℝ :=
  (1+h)*(A*V-B)*g/(1+h*V*g)

theorem meanSlopeScaleTerm_mono_variance {g A B V₀ V h : ℝ} (hg : 0 ≤ g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hV₀ : 0 ≤ V₀) (hV : V₀ ≤ V) (hh : 0 ≤ h) :
    meanSlopeScaleTerm g A B V₀ h ≤ meanSlopeScaleTerm g A B V h := by
  have hV' := hV₀.trans hV
  have hD₀ : 0 < 1+h*V₀*g := by positivity
  have hD : 0 < 1+h*V*g := by positivity
  unfold meanSlopeScaleTerm
  apply (div_le_div_iff₀ hD₀ hD).mpr
  have he :
      (1+h)*(A*V-B)*g*(1+h*V₀*g)-(1+h)*(A*V₀-B)*g*(1+h*V*g) =
        ((1+h)*g)*(A+B*h*g)*(V-V₀) := by ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hV)

theorem meanSlopeScaleTerm_ge_endpoint {g A B V₀ V h hm : ℝ} (hg : 0 ≤ g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hV₀ : 0 ≤ V₀) (hV : V₀ ≤ V) (hh : 0 ≤ h) (hHm : h ≤ hm) :
    min (meanSlopeScaleTerm g A B V₀ 0) (meanSlopeScaleTerm g A B V₀ hm) ≤
      meanSlopeScaleTerm g A B V h := by
  apply le_trans _ (meanSlopeScaleTerm_mono_variance hg hA hB hV₀ hV hh)
  have hCompare {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
      (hS : 0 ≤ (t-s)*(A*V₀-B)*(1-V₀*g)) :
      meanSlopeScaleTerm g A B V₀ s ≤ meanSlopeScaleTerm g A B V₀ t := by
    have hs' : 0 < 1+s*V₀*g := by positivity
    have ht' : 0 < 1+t*V₀*g := by positivity
    unfold meanSlopeScaleTerm
    apply (div_le_div_iff₀ hs' ht').mpr
    have h := mul_nonneg hS hg
    nlinarith only [h]
  by_cases hp : 0 ≤ (A*V₀-B)*(1-V₀*g)
  · exact (min_le_left _ _).trans (hCompare le_rfl hh (by
      rw [sub_zero,mul_assoc]
      exact mul_nonneg hh hp))
  · exact (min_le_right _ _).trans (hCompare (hh.trans hHm) hh (by
      rw [mul_assoc]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hHm) (le_of_not_ge hp)))

theorem meanSlopeScaleTerm_add_ge_cap {g A B V₀ V h ν : ℝ} (hg : 0 ≤ g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hV₀ : 0 ≤ V₀) (hV : V₀ ≤ V) (hh : 0 ≤ h) (hν : h*V ≤ ν) :
    (A*V₀+B)*g/(1+ν*g) ≤ meanSlopeScaleTerm g A (-B) V h := by
  have hV' := hV₀.trans hV
  have hD : 0 < 1+h*V*g := by positivity
  have hD' : 1+h*V*g ≤ 1+ν*g := add_le_add_right (mul_le_mul_of_nonneg_right hν hg) 1
  have hN : 0 ≤ (A*V₀+B)*g := by positivity
  have hNum : (A*V₀+B)*g ≤ (A*V+B)*g :=
    mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_left hV hA) B) hg
  unfold meanSlopeScaleTerm
  rw [sub_neg_eq_add,mul_assoc]
  exact (div_le_div_of_nonneg_left hN hD hD').trans
    (div_le_div_of_nonneg_right (hNum.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hh]))) hD.le)

end Chord.AnalyticKernel
